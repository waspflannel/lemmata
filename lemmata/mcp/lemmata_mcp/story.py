"""Story Mode: one versioned JSON document per story, in the whiteboard's `stories` table.

A Story worker follows one everyday idea on one open leaf (stages in story_contract.md) and
writes every stage into the same document through `whiteboard.story_record`. Lean stays the
authority: a step is checked only when its board lemma is proved, of this challenge, with the
step's frozen name, statement and dependencies, and the story counts as bridged only when the
goal tree shows the leaf resolved by a lemma built on the bridge step.

Writes are revision-checked and run in one IMMEDIATE transaction each, so two workers (or a
resume racing an old round) cannot allocate duplicate story numbers or lose an update.
"""

from __future__ import annotations

import json
import os
import re
import sqlite3
import time
from collections.abc import Callable
from contextlib import closing
from pathlib import Path
from typing import Any

from . import board
from .common import PACKAGE_DIR

SCHEMA_VERSION = 1
EXPORT_VERSION = 1
MAX_STORIES = 2
MAX_FAILURES = 2  # a failed step or freeze gets one repair
STAGES = ("anchor", "story", "map", "obstacle", "solve", "translate", "check", "done")
STAGE_FIELDS = (
    ("story", "story"),
    ("map", "dictionary"),
    ("obstacle", "obstacle"),
    ("solve", "solution"),
    ("translate", "lemmas"),
)
FIELDS = (
    "target",
    "story",
    "dictionary",
    "obstacle",
    "solution",
    "translation",
    "lemmas",
    "faithfulness",
)
DIRECTIONS = ("forward", "backward", "both")
LEAN_NAME = re.compile(r"^[^\W\d][\w.'!?₀-₉]*$")
LIVE_GOAL = ("open", "split")


def contract() -> str:
    return (PACKAGE_DIR / "story_contract.md").read_text(encoding="utf-8")


# --- document --------------------------------------------------------------------------------


def _load(db: sqlite3.Connection, problem: str, story_no: int) -> dict[str, Any]:
    row = db.execute(
        "SELECT doc FROM stories WHERE problem = ? AND story_no = ?", (problem, story_no)
    ).fetchone()
    if row is None:
        raise ValueError(f"no story {story_no} for {problem}")
    return json.loads(row["doc"])


def _save(db: sqlite3.Connection, doc: dict[str, Any]) -> None:
    doc["updated_at"] = time.time()
    db.execute(
        "UPDATE stories SET status = ?, revision = ?, doc = ?, updated_at = ?"
        " WHERE problem = ? AND story_no = ?",
        (
            doc["status"],
            doc["revision"],
            json.dumps(doc, ensure_ascii=False),
            doc["updated_at"],
            doc["challenge_id"],
            doc["story_no"],
        ),
    )


def _stage(doc: dict[str, Any]) -> str:
    if doc["bridge"] and doc["bridge"].get("outcome") in ("closed", "refuted"):
        return "done"
    if doc["frozen"]:
        return "check"
    stage = "anchor"
    for name, field in STAGE_FIELDS:
        if doc.get(field):
            stage = name
    return stage


def _end(doc: dict[str, Any], status: str, reason: str) -> None:
    doc["status"], doc["reason"] = status, reason


def _accepted(doc: dict[str, Any]) -> dict[Any, dict[str, Any]]:
    return {c["step_id"]: c for c in doc["checks"] if c["outcome"] == "accepted"}


def _steps(doc: dict[str, Any]) -> list[dict[str, Any]]:
    return [s for s in doc.get("lemmas") or [] if isinstance(s, dict)]


def summary(doc: dict[str, Any]) -> dict[str, Any]:
    """Status line data: obstacle, checked/total and the first open step."""
    accepted = _accepted(doc)
    steps = _steps(doc)
    first = next((s for s in steps if s.get("id") not in accepted), None)
    obstacle = doc.get("obstacle") or {}
    return {
        "story_no": doc["story_no"],
        "status": doc["status"],
        "stage": doc["stage"],
        "goal_id": doc["goal_id"],
        "revision": doc["revision"],
        "reason": doc["reason"],
        "setting": (doc.get("story") or {}).get("setting"),
        "obstacle": obstacle.get("text") if isinstance(obstacle, dict) else None,
        "checked": sum(s.get("id") in accepted for s in steps),
        "total": len(steps),
        "first_open": (
            {"step_id": first.get("id"), "statement": first.get("statement")} if first else None
        ),
        "bridge": doc["bridge"],
    }


def _resolution(db: sqlite3.Connection, doc: dict[str, Any]) -> str:
    """`live`, `bridged` (the leaf resolved by a lemma built on the accepted bridge step) or
    `superseded` (resolved otherwise, or under a dead split)."""
    try:
        goal = board.live_goal(doc["challenge_id"], doc["goal_id"], db)
    except ValueError:
        return "superseded"
    if goal["status"] in LIVE_GOAL:
        return "live"
    steps = _steps(doc)
    bridge = _accepted(doc).get(steps[-1].get("id")) if steps else None
    kind = steps[-1].get("bridge") if steps else None
    wanted = {"close": "closed", "refute": "refuted"}.get(kind or "")
    if bridge and goal["status"] == wanted and goal["lemma_id"] is not None:
        try:
            chain = board.lemma_chain([goal["lemma_id"]], db)
        except ValueError:
            chain = []
        if bridge["lemma_id"] in chain:
            return "bridged"
    return "superseded"


def _refresh(db: sqlite3.Connection, doc: dict[str, Any]) -> None:
    """End an active story whose leaf is no longer live."""
    if doc["status"] != "active":
        return
    state = _resolution(db, doc)
    if state == "bridged":
        goal = board.live_goal(doc["challenge_id"], doc["goal_id"], db)
        doc["bridge"] = {"outcome": goal["status"], "goal_lemma_id": goal["lemma_id"]}
        _end(doc, "bridged", f"goal {doc['goal_id']} {goal['status']} through the bridge step")
    elif state == "superseded":
        _end(doc, "superseded", f"goal {doc['goal_id']} was resolved or dropped by other work")
    doc["stage"] = _stage(doc)


# --- mapping checks ---------------------------------------------------------------------------


def _ids(items: Any) -> list[Any]:
    return [i.get("id") for i in items if isinstance(i, dict)] if isinstance(items, list) else []


def _list(value: Any) -> list[Any]:
    return value if isinstance(value, list) else []


def mapping_problems(db: sqlite3.Connection, doc: dict[str, Any]) -> list[str]:
    """References, dependency order and coverage. The worker explains the semantics; this
    only refuses what can be refuted mechanically."""
    out: list[str] = []
    target = doc.get("target") or {}
    story = doc.get("story") or {}
    claims = _list(story.get("claims"))
    claim_ids = set(_ids(claims))
    dictionary = _list(doc.get("dictionary"))
    dict_ids = _ids(dictionary)
    solution = _list(doc.get("solution"))
    action_ids = set(_ids(solution))
    steps = _steps(doc)
    step_ids = _ids(steps)
    faith = doc.get("faithfulness") or {}
    known = claim_ids | set(dict_ids) | set(step_ids)

    if not target.get("goal_statement"):
        out.append("target.goal_statement is missing")
    if not claims:
        out.append("story.claims is empty")
    if len(set(dict_ids)) != len(dict_ids) or None in dict_ids:
        out.append("dictionary ids must be present and unique")
    for entry in dictionary:
        if not entry.get("math"):
            out.append(f"dictionary {entry.get('id')}: no math expression")
        if entry.get("direction") not in DIRECTIONS:
            out.append(f"dictionary {entry.get('id')}: direction must be one of {DIRECTIONS}")
    for claim in claims:
        refs = _list(claim.get("dictionary_ids"))
        if claim.get("scenery"):
            continue
        if not refs:
            out.append(f"claim {claim.get('id')}: unmapped (no dictionary ids, not scenery)")
        cid = claim.get("id")
        out += [f"claim {cid}: unknown dictionary id {r}" for r in refs if r not in dict_ids]
    obstacle = doc.get("obstacle") or {}
    if not (obstacle.get("text") and obstacle.get("missing_implication")):
        out.append("obstacle needs text and missing_implication")
    blocked = _list(obstacle.get("claim_ids"))
    out += [f"obstacle: unknown claim {c}" for c in blocked if c not in claim_ids]
    if not solution:
        out.append("solution is empty")
    obligations = _list(faith.get("obligations"))
    covered = {o.get("action_id") for o in obligations if o.get("step_id") in step_ids}
    for action in solution:
        aid = action.get("id")
        if not _list(action.get("dictionary_ids")):
            out.append(f"action {aid}: unmapped (no dictionary ids)")
        refs = _list(action.get("dictionary_ids"))
        out += [f"action {aid}: unknown dictionary id {r}" for r in refs if r not in dict_ids]
        cited = _list(action.get("claim_ids"))
        out += [f"action {aid}: unknown claim {c}" for c in cited if c not in claim_ids]
        if action.get("new_assumption") and aid not in covered:
            out.append(f"action {aid}: new assumption without an obligation proved by a step")
    translated = {t.get("action_id") for t in _list(doc.get("translation"))}
    out += [f"action {a}: not translated" for a in sorted(action_ids - translated, key=str)]
    for t in _list(doc.get("translation")):
        aid = t.get("action_id")
        out += [f"translation of {aid}: unknown step {s}" for s in _list(t.get("step_ids"))
                if s not in step_ids]
    if not steps:
        out.append("lemmas is empty")
    if len(set(step_ids)) != len(step_ids) or None in step_ids:
        out.append("lemma step ids must be present and unique")
    names = [s.get("name") for s in steps]
    if len(set(names)) != len(names):
        out.append("lemma names must be unique")
    for index, step in enumerate(steps):
        sid = step.get("id")
        if not (isinstance(step.get("name"), str) and LEAN_NAME.match(step["name"])):
            out.append(f"step {sid}: name must be a Lean identifier")
        if not step.get("statement"):
            out.append(f"step {sid}: no statement")
        for dep in _list(step.get("deps")):
            if isinstance(dep, int) and not isinstance(dep, bool):
                row = db.execute("SELECT problem, status FROM lemmas WHERE id = ?", (dep,))
                found = row.fetchone()
                if found is None or found["problem"] != doc["challenge_id"]:
                    out.append(f"step {sid}: board lemma {dep} is not a lemma of this challenge")
                elif found["status"] != "proved":
                    out.append(f"step {sid}: board lemma {dep} is not proved")
            elif dep not in step_ids[:index]:
                out.append(f"step {sid}: dependency {dep} is not a strictly earlier step")
        last = index == len(steps) - 1
        if step.get("bridge") and not last:
            out.append(f"step {sid}: only the last step is the bridge")
        if last and step.get("bridge") not in ("close", "refute"):
            out.append(f"step {sid}: the last step must be the bridge (close or refute)")
    if not faith.get("lost_case"):
        out.append("faithfulness.lost_case is missing (a hard configuration an easier story loses)")
    if not faith.get("tried"):
        out.append("faithfulness.tried is missing (the lost case tried against the solution)")
    conditions = _list(faith.get("conditions"))
    if not conditions:
        out.append("faithfulness.conditions is empty (binders, side conditions, conclusion)")
    out += [
        f"condition {c.get('condition')!r}: carried_by must name a claim, dictionary or step"
        for c in conditions
        if c.get("carried_by") not in known
    ]
    return out


# --- operations -------------------------------------------------------------------------------


def _begin() -> sqlite3.Connection:
    db = board.connect()
    db.execute("BEGIN IMMEDIATE")
    return db


def _write(
    problem: str,
    story_no: int | None,
    revision: int | None,
    change: Callable[[sqlite3.Connection, dict[str, Any]], dict[str, Any]],
) -> dict[str, Any]:
    """Load, check the revision, end a story whose leaf went stale, apply `change`, save."""
    if story_no is None or revision is None:
        raise ValueError("story_no and revision are required")
    with closing(_begin()) as db:
        try:
            doc = _load(db, problem, story_no)
            if doc["revision"] != revision:
                raise ValueError(
                    f"stale revision {revision}; story {story_no} is at {doc['revision']}:"
                    " read and retry"
                )
            _refresh(db, doc)
            result = change(db, doc) if doc["status"] == "active" else {"ended": True}
            doc["revision"] += 1
            doc["stage"] = _stage(doc)
            _save(db, doc)
            db.execute("COMMIT")
        except BaseException:
            db.execute("ROLLBACK")
            raise
    return {**result, "summary": summary(doc)}


def start(problem: str, goal_id: int, attempt_id: str | None) -> dict[str, Any]:
    from .verdict_server import _challenge

    _challenge(problem)
    with closing(_begin()) as db:
        try:
            active = db.execute(
                "SELECT story_no FROM stories WHERE problem = ? AND status = 'active'", (problem,)
            ).fetchone()
            if active:
                doc = _load(db, problem, active["story_no"])
                _refresh(db, doc)
                if doc["status"] == "active":
                    db.execute("ROLLBACK")
                    return {"resumed": True, "story": doc, "summary": summary(doc)}
                doc["revision"] += 1
                _save(db, doc)
            count = db.execute(
                "SELECT COUNT(*) AS n FROM stories WHERE problem = ?", (problem,)
            ).fetchone()["n"]
            if count >= MAX_STORIES:
                raise ValueError(f"story budget used: {MAX_STORIES} stories per challenge")
            goal = board.live_goal(problem, goal_id, db)
            if goal["status"] != "open":
                raise ValueError(f"goal {goal_id} is {goal['status']}; start on an open leaf")
            ancestors, current = [], goal["parent_id"]
            while current is not None:
                ancestors.append(current)
                current = db.execute(
                    "SELECT parent_id FROM goals WHERE id = ?", (current,)
                ).fetchone()["parent_id"]
            now = time.time()
            doc: dict[str, Any] = {
                "schema_version": SCHEMA_VERSION,
                "challenge_id": problem,
                "goal_id": goal_id,
                "goal_hash": goal["stmt_hash"],
                "story_no": count + 1,
                "attempt_id": attempt_id,
                "revision": 1,
                "stage": "anchor",
                "status": "active",
                "reason": None,
                "target": {
                    "goal_statement": goal["lean_statement"],
                    "informal": goal["informal"],
                    "ancestors": ancestors,
                },
                **{field: None for field in FIELDS if field != "target"},
                "frozen": False,
                "freeze_failures": 0,
                "checks": [],
                "bridge": None,
                "created_at": now,
                "updated_at": now,
            }
            db.execute(
                "INSERT INTO stories (problem, story_no, status, revision, doc, updated_at)"
                " VALUES (?, ?, 'active', 1, ?, ?)",
                (problem, doc["story_no"], json.dumps(doc, ensure_ascii=False), now),
            )
            db.execute("COMMIT")
        except BaseException:
            if db.in_transaction:
                db.execute("ROLLBACK")
            raise
    return {"resumed": False, "story": doc, "summary": summary(doc)}


def update(problem: str, story_no: int | None, revision: int | None, fields: dict[str, Any]):
    unknown = sorted(set(fields) - set(FIELDS))
    if unknown:
        raise ValueError(f"unknown fields {unknown}; allowed {list(FIELDS)}")

    def change(db: sqlite3.Connection, doc: dict[str, Any]) -> dict[str, Any]:
        if doc["frozen"]:
            raise ValueError("the mapping and statements are frozen; record checks only")
        setting = " ".join(str((fields.get("story") or {}).get("setting") or "").lower().split())
        if setting:
            for row in db.execute(
                "SELECT story_no, doc FROM stories WHERE problem = ? AND story_no != ?",
                (problem, story_no),
            ):
                other = (json.loads(row["doc"]).get("story") or {}).get("setting") or ""
                if " ".join(other.lower().split()) == setting:
                    raise ValueError(f"duplicate idea: story {row['story_no']} used this setting")
        if "target" in fields:
            if not isinstance(fields["target"], dict):
                raise ValueError("target must be an object")
            fixed = {k: doc["target"][k] for k in ("goal_statement", "informal", "ancestors")}
            fields["target"] = {**fields["target"], **fixed}
        doc.update(fields)
        return {"updated": sorted(fields)}

    return _write(problem, story_no, revision, change)


def freeze(problem: str, story_no: int | None, revision: int | None) -> dict[str, Any]:
    def change(db: sqlite3.Connection, doc: dict[str, Any]) -> dict[str, Any]:
        if doc["frozen"]:
            return {"frozen": True}
        problems = mapping_problems(db, doc)
        if problems:
            doc["freeze_failures"] += 1
            if doc["freeze_failures"] >= MAX_FAILURES:
                _end(doc, "abandoned", "mapping incomplete after one revision: " + problems[0])
            return {"frozen": False, "problems": problems}
        doc["frozen"] = True
        return {"frozen": True}

    return _write(problem, story_no, revision, change)


def _expected_deps(doc: dict[str, Any], step: dict[str, Any]) -> list[int] | str:
    """The step's board dependencies, or the id of a prerequisite that has not passed."""
    accepted = _accepted(doc)
    out = []
    for dep in _list(step.get("deps")):
        if isinstance(dep, int) and not isinstance(dep, bool):
            out.append(dep)
        elif dep in accepted:
            out.append(accepted[dep]["lemma_id"])
        else:
            return str(dep)
    return out


def check(
    problem: str,
    story_no: int | None,
    revision: int | None,
    step_id: str | None,
    lemma_id: int | None,
    diagnostic: str | None,
) -> dict[str, Any]:
    def change(db: sqlite3.Connection, doc: dict[str, Any]) -> dict[str, Any]:
        lid = lemma_id
        if not doc["frozen"]:
            raise ValueError("freeze the mapping before checking steps")
        step = next((s for s in _steps(doc) if s.get("id") == step_id), None)
        if step is None:
            raise ValueError(f"no step {step_id!r}")
        if step_id in _accepted(doc):
            return {"accepted": True, "already": True}
        expected = _expected_deps(doc, step)
        if isinstance(expected, str):
            raise ValueError(f"step {step_id}: prerequisite {expected} has not passed")
        record = {"step_id": step_id, "statement": step["statement"], "at": time.time()}

        def fail(text: str, outcome: str = "failed") -> dict[str, Any]:
            doc["checks"].append(
                {**record, "outcome": outcome, "diagnostic": text, "lemma_id": lid}
            )
            failures = sum(
                c["step_id"] == step_id and c["outcome"] != "accepted" for c in doc["checks"]
            )
            if failures >= MAX_FAILURES:
                _end(doc, "abandoned", f"step {step_id} failed after one repair: {text}")
            return {"accepted": False, "diagnostic": text, "failures": failures}

        if lid is None and diagnostic:
            return fail(diagnostic)
        row = None
        if lid is None:  # reconcile an earlier registration before re-registering
            rows = db.execute(
                "SELECT id FROM lemmas WHERE problem = ? AND name = ? AND status = 'proved'",
                (problem, step["name"]),
            ).fetchall()
            if len(rows) != 1:
                return {
                    "accepted": False,
                    "registered": False,
                    "next": f"lean.register_lemma(problem, name={step['name']!r}, informal, code,"
                    f" lean_statement=<step statement>, use_lemmas={expected}), then check with"
                    " its lemma_id",
                }
            lid = rows[0]["id"]
        try:
            row = board.lemma_row(lid, db)
        except ValueError:
            return fail(f"lemma {lid} does not exist", "rejected")
        problems = []
        if row["problem"] != problem:
            problems.append(f"lemma {lid} belongs to {row['problem']}")
        if row["status"] != "proved" or not row["lean_source"]:
            problems.append(f"lemma {lid} is {row['status']}, not proved")
        if row["name"] != step["name"]:
            problems.append(f"lemma {lid} is named {row['name']!r}, not {step['name']!r}")
        if board.normalize_goal(row["lean_statement"] or "") != board.normalize_goal(
            step["statement"]
        ):
            problems.append(f"lemma {lid} was not checked against the step statement")
        if sorted(row["deps"]) != sorted(expected):
            problems.append(f"lemma {lid} uses {row['deps']}, the step needs {expected}")
        if problems:
            return fail("; ".join(problems), "rejected")
        doc["checks"].append(
            {
                **record,
                "outcome": "accepted",
                "lemma_id": lid,
                "name": row["name"],
                "proof_ref": row["proof_ref"],
                "deps": row["deps"],
            }
        )
        return {"accepted": True, "lemma_id": lid}

    return _write(problem, story_no, revision, change)


def bridge(
    problem: str, story_no: int | None, revision: int | None, diagnostic: str | None
) -> dict[str, Any]:
    def change(db: sqlite3.Connection, doc: dict[str, Any]) -> dict[str, Any]:
        steps = _steps(doc)
        if not doc["frozen"] or not steps or steps[-1].get("id") not in _accepted(doc):
            raise ValueError("the bridge step is not checked yet")
        failures = sum(1 for c in doc["checks"] if c["step_id"] == "bridge")
        text = diagnostic or "the goal tool did not resolve the leaf"
        doc["checks"].append(
            {"step_id": "bridge", "outcome": "failed", "diagnostic": text, "at": time.time()}
        )
        doc["bridge"] = {"outcome": "failed", "diagnostic": text}
        if failures + 1 >= MAX_FAILURES:
            _end(doc, "abandoned", f"bridge failed after one repair: {text}")
        return {"bridged": False, "diagnostic": text}

    # A resolved leaf is detected by _refresh inside _write before `change` runs.
    result = _write(problem, story_no, revision, change)
    if result.get("ended"):
        result["bridged"] = result["summary"]["status"] == "bridged"
    return result


def abandon(problem: str, story_no: int | None, revision: int | None, reason: str | None):
    if not reason:
        raise ValueError("abandon needs a reason")

    def change(db: sqlite3.Connection, doc: dict[str, Any]) -> dict[str, Any]:
        _end(doc, "abandoned", reason)
        return {"abandoned": True}

    return _write(problem, story_no, revision, change)


def stories(problem: str) -> list[dict[str, Any]]:
    """Every story of a challenge, stale active ones ended first (board authoritative)."""
    with closing(_begin()) as db:
        try:
            docs = [
                json.loads(r["doc"])
                for r in db.execute(
                    "SELECT doc FROM stories WHERE problem = ? ORDER BY story_no", (problem,)
                )
            ]
            for doc in docs:
                if doc["status"] == "active":
                    _refresh(db, doc)
                    if doc["status"] != "active":
                        doc["revision"] += 1
                        _save(db, doc)
            db.execute("COMMIT")
        except BaseException:
            db.execute("ROLLBACK")
            raise
    return docs


def read(problem: str, story_no: int | None) -> dict[str, Any]:
    docs = stories(problem)
    if story_no is not None:
        doc = next((d for d in docs if d["story_no"] == story_no), None)
        if doc is None:
            raise ValueError(f"no story {story_no} for {problem}")
        return {"story": doc, "summary": summary(doc)}
    active = next((d for d in docs if d["status"] == "active"), None)
    return {"stories": [summary(d) for d in docs], "active": active, "budget": MAX_STORIES}


def rank(docs: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Most successful first: a bridged story, then the longest checked chain, then newest."""
    return sorted(
        docs,
        key=lambda d: (d["status"] == "bridged", summary(d)["checked"], d["story_no"]),
        reverse=True,
    )


def export(problem: str, path: Path) -> dict[str, Any]:
    """Write the portable checkpoint `<Name>-stories.json` atomically; return summaries."""
    docs = stories(problem)
    data = {
        "version": EXPORT_VERSION,
        "challenge_id": problem,
        "exported_at": time.time(),
        "stories": docs,
    }
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f"{path.name}.{os.getpid()}.tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=1), encoding="utf-8")
    os.replace(tmp, path)
    return {"file": str(path), "stories": [summary(d) for d in docs]}
