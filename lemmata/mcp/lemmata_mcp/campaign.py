"""Budgeted campaign queue over many challenges (I.10). Operator side.

  campaign init RUN --targets FILE --wall-s S --tokens T --per-problem-s S
                    --per-problem-tokens T [--triage-s S]      rank the queue (triage)
  campaign claim RUN --owner ID                                 one driver per run
  campaign next RUN                                             the next action
  campaign reserve RUN --owner ID --challenge CID --round N     reserve an attempt id
  campaign record RUN --owner ID --run-jsonl FILE               ingest round records
  campaign advance RUN --owner ID [--oma DIR]                   run one port/check stage
  campaign status RUN                                           queue, attempts, totals

State: STATE/campaigns/<RUN>/campaign.db, written in transactions. A campaign only launches
rounds (through campaign.ps1) and runs `lts port` / `lts check` for accepted Left to Solve
proofs: no campaign state or action can submit, push, open a pull request or approve
anything, and verdicts come only from the verdict database. Token budgets are admission
budgets checked at completed-usage boundaries (turn.completed), never exact mid-round limits.
"""

from __future__ import annotations

import argparse
import json
import re
import sqlite3
import sys
import time
import uuid
from contextlib import closing
from pathlib import Path
from typing import Any

from . import triage, verdict_server
from .common import STATE

RUN_SLUG = re.compile(r"[a-z0-9][a-z0-9_-]{0,63}")
CHECK_RESERVE_S = 1800  # wall time kept back for an lts check
ROUND_CAP_S = 1800  # per-round hard cap (rounds.ps1 -RoundCapHours 0.5)
NO_PROGRESS_ROUNDS = 2
SCHEMA = """
CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS queue (
  challenge_id TEXT PRIMARY KEY,
  problem_id TEXT,
  position INTEGER NOT NULL,
  rank INTEGER NOT NULL,
  score INTEGER NOT NULL,
  status TEXT NOT NULL,
  factors TEXT NOT NULL,
  stage TEXT NOT NULL,          -- run | port | check | done | paused
  disposition TEXT,
  rounds INTEGER NOT NULL DEFAULT 0,
  wall_s REAL NOT NULL DEFAULT 0,
  tokens INTEGER NOT NULL DEFAULT 0,
  no_progress INTEGER NOT NULL DEFAULT 0,
  receipts TEXT NOT NULL DEFAULT '{}'
);
CREATE TABLE IF NOT EXISTS skipped (target TEXT PRIMARY KEY, reason TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS attempts (
  attempt_id TEXT PRIMARY KEY,
  challenge_id TEXT NOT NULL,
  round INTEGER NOT NULL,
  status TEXT NOT NULL,         -- reserved | completed | unknown_usage
  reserved_tokens INTEGER NOT NULL,
  tokens INTEGER,
  wall_s REAL,
  overshoot INTEGER,
  record TEXT,
  reserved_at REAL NOT NULL,
  completed_at REAL
);
"""


class CampaignError(Exception):
    pass


def _db(run: str, create: bool = False) -> sqlite3.Connection:
    if not RUN_SLUG.fullmatch(run):
        raise CampaignError("run id must be a lowercase slug: [a-z0-9][a-z0-9_-]*")
    path = STATE / "campaigns" / run / "campaign.db"
    if not create and not path.exists():
        raise CampaignError(f"no campaign {run!r}")
    path.parent.mkdir(parents=True, exist_ok=True)
    db = sqlite3.connect(path, timeout=30, isolation_level=None)
    db.row_factory = sqlite3.Row
    db.executescript(SCHEMA)
    return db


def _meta(db: sqlite3.Connection) -> dict[str, Any]:
    return {r["key"]: json.loads(r["value"]) for r in db.execute("SELECT * FROM meta")}


def _set(db: sqlite3.Connection, **values: Any) -> None:
    for key, value in values.items():
        db.execute("INSERT OR REPLACE INTO meta VALUES (?, ?)", (key, json.dumps(value)))


def _owner(db: sqlite3.Connection, owner: str | None) -> None:
    held = _meta(db).get("owner")
    if owner is None or held != owner:
        raise CampaignError(f"the run is owned by {held!r}; claim it first")


def _terminal(challenge_id: str) -> dict[str, Any] | None:
    """The latest accepted PROVED/DISPROVED of the challenge (verdict database only)."""
    with closing(verdict_server.connect()) as db:
        row = db.execute(
            "SELECT id, verdict, certificate FROM submissions WHERE challenge_id = ?"
            " AND accepted = 1 AND verdict IN ('PROVED', 'DISPROVED') ORDER BY id DESC LIMIT 1",
            (challenge_id,),
        ).fetchone()
    if row is None:
        return None
    return {
        "submission_id": row["id"],
        "verdict": row["verdict"],
        "lean_proof": bool(json.loads(row["certificate"]).get("proof")),
    }


def rank_queue(targets: list[str], triage_s: float) -> tuple[list[dict], list[dict], float]:
    """Triage each target, de-duplicate by frozen challenge, sort by score (descending),
    then input order. Returns (ranked, skipped, seconds spent)."""
    started = time.monotonic()
    ranked, skipped, seen = [], [], set()
    for position, target in enumerate(targets):
        try:
            report = triage.triage(target, triage_s)
        except (ValueError, RuntimeError) as e:
            skipped.append({"target": target, "reason": str(e)})
            continue
        c = report["challenge"]
        if c is None:
            skipped.append({"target": target, "reason": "text-only or not imported"})
            continue
        if c["id"] in seen:
            skipped.append({"target": target, "reason": f"duplicate of challenge {c['id']}"})
            continue
        seen.add(c["id"])
        if report["status"] == "already-solved":
            skipped.append({"target": target, "reason": "solved upstream"})
            continue
        if (done := _terminal(c["id"])) is not None:
            skipped.append(
                {"target": target, "reason": f"already accepted locally: {done['verdict']}"}
            )
            continue
        ranked.append(
            {
                "challenge_id": c["id"],
                "problem_id": report["left_to_solve_id"],
                "position": position,
                "score": report["score"],
                "status": report["status"],  # upstream-unknown stays labelled
                "factors": report["factors"],
            }
        )
    ranked.sort(key=lambda r: (-r["score"], r["position"]))
    return ranked, skipped, time.monotonic() - started


def init(args: argparse.Namespace) -> dict[str, Any]:
    targets = [
        line.strip()
        for line in Path(args.targets).read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.startswith("#")
    ]
    db = _db(args.run, create=True)
    if _meta(db):
        raise CampaignError(f"campaign {args.run!r} already exists")
    ranked, skipped, spent = rank_queue(targets, args.triage_s)
    budgets = {
        "wall_s": args.wall_s,
        "tokens": args.tokens,
        "per_problem_s": args.per_problem_s,
        "per_problem_tokens": args.per_problem_tokens,
    }
    now = time.time()
    db.execute("BEGIN IMMEDIATE")
    _set(db, budgets=budgets, created=now, deadline=now - spent + args.wall_s, triage_s=spent)
    _set(db, wall_used=spent, tokens_used=0, max_turn_tokens=0)
    for rank, r in enumerate(ranked):
        db.execute(
            "INSERT INTO queue (challenge_id, problem_id, position, rank, score, status, factors,"
            " stage) VALUES (?, ?, ?, ?, ?, ?, ?, 'run')",
            (r["challenge_id"], r["problem_id"], r["position"], rank, r["score"], r["status"],
             json.dumps(r["factors"])),
        )  # fmt: skip
    for s in skipped:
        db.execute("INSERT OR REPLACE INTO skipped VALUES (?, ?)", (s["target"], s["reason"]))
    db.execute("COMMIT")
    return {"run_id": args.run, "ranked": ranked, "skipped": skipped, "budgets": budgets}


def claim(args: argparse.Namespace) -> dict[str, Any]:
    db = _db(args.run)
    db.execute("BEGIN IMMEDIATE")
    held = _meta(db).get("owner")
    if held not in (None, args.owner) and not args.force:
        db.execute("ROLLBACK")
        raise CampaignError(f"run already owned by {held!r} (pass --force after checking)")
    _set(db, owner=args.owner)
    db.execute("COMMIT")
    return {"run_id": args.run, "owner": args.owner}


def _reconcile(db: sqlite3.Connection) -> None:
    """Verdicts first: a challenge with an accepted verdict leaves the run stage."""
    for item in db.execute("SELECT * FROM queue WHERE stage IN ('run', 'paused')").fetchall():
        done = _terminal(item["challenge_id"])
        if done is None:
            continue
        if item["problem_id"] and done["lean_proof"]:
            stage, why = "port", f"accepted {done['verdict']} with a Lean proof: port then check"
        elif item["problem_id"]:
            stage, why = "done", "solved locally by witness replay; no Lean port available"
        else:
            stage, why = "done", f"accepted {done['verdict']}"
        db.execute(
            "UPDATE queue SET stage = ?, disposition = ? WHERE challenge_id = ?",
            (stage, why, item["challenge_id"]),
        )


def _remaining(db: sqlite3.Connection, item: sqlite3.Row | None = None) -> dict[str, Any]:
    m = _meta(db)
    b = m["budgets"]
    out = {
        "wall_s": round(m["deadline"] - time.time(), 1),
        "tokens": b["tokens"] - m["tokens_used"],
    }
    if item is not None:
        out["problem_wall_s"] = round(b["per_problem_s"] - item["wall_s"], 1)
        out["problem_tokens"] = b["per_problem_tokens"] - item["tokens"]
    return out


def _estimate(db: sqlite3.Connection, challenge_id: str) -> int:
    """Next-turn cost: the largest completed attempt of this problem, else of the run."""
    row = db.execute(
        "SELECT MAX(tokens) AS t FROM attempts WHERE challenge_id = ? AND status = 'completed'",
        (challenge_id,),
    ).fetchone()
    return int(row["t"] or _meta(db).get("max_turn_tokens") or 0)


def next_action(db: sqlite3.Connection) -> dict[str, Any]:
    db.execute("BEGIN IMMEDIATE")
    try:
        _reconcile(db)
        db.execute("COMMIT")
    except BaseException:
        db.execute("ROLLBACK")
        raise
    left = _remaining(db)
    if db.execute("SELECT 1 FROM attempts WHERE status = 'unknown_usage'").fetchone():
        return {
            "action": "stop",
            "remaining": left,
            "reason": "an attempt has no usage record: reconcile it before launching more",
        }
    for item in db.execute("SELECT * FROM queue WHERE stage IN ('port', 'check') ORDER BY rank"):
        if left["wall_s"] < 60:
            break
        return {
            "action": item["stage"],
            "challenge_id": item["challenge_id"],
            "problem_id": item["problem_id"],
            "remaining": left,
            "reason": item["disposition"],
        }
    if left["wall_s"] <= 0:
        return {"action": "stop", "remaining": left, "reason": "wall budget exhausted"}
    reasons = []
    for item in db.execute("SELECT * FROM queue WHERE stage = 'run' ORDER BY rank"):
        mine = _remaining(db, item)
        pending = db.execute(
            "SELECT attempt_id FROM attempts WHERE challenge_id = ? AND status = 'reserved'",
            (item["challenge_id"],),
        ).fetchone()
        if pending:  # reserved or running, no record: never silently spend again
            db.execute(
                "UPDATE queue SET stage = 'paused', disposition = ? WHERE challenge_id = ?",
                (f"attempt {pending['attempt_id']} has no record: reconcile", item["challenge_id"]),
            )
            reasons.append(f"{item['challenge_id']}: paused (unrecorded attempt)")
            continue
        estimate = _estimate(db, item["challenge_id"])
        if item["no_progress"] >= NO_PROGRESS_ROUNDS:
            db.execute(
                "UPDATE queue SET stage = 'done', disposition = 'no goal-tree progress'"
                " WHERE challenge_id = ?",
                (item["challenge_id"],),
            )
            reasons.append(f"{item['challenge_id']}: no progress")
            continue
        if mine["problem_wall_s"] <= 0 or mine["problem_tokens"] <= 0:
            db.execute(
                "UPDATE queue SET stage = 'done', disposition = 'problem budget exhausted'"
                " WHERE challenge_id = ?",
                (item["challenge_id"],),
            )
            reasons.append(f"{item['challenge_id']}: problem budget exhausted")
            continue
        if estimate > min(mine["tokens"], mine["problem_tokens"]):
            reasons.append(f"{item['challenge_id']}: next turn ~{estimate} tokens exceeds budget")
            continue
        reserve_s = CHECK_RESERVE_S * bool(item["problem_id"])
        cap = min(mine["wall_s"] - reserve_s, mine["problem_wall_s"], ROUND_CAP_S)
        if cap < 60:
            reasons.append(f"{item['challenge_id']}: under a minute of wall time left")
            continue
        slug = re.sub(r"[^A-Za-z0-9._-]", "-", item["problem_id"] or item["challenge_id"])[:48]
        return {
            "action": "run",
            "challenge_id": item["challenge_id"],
            "problem_id": item["problem_id"],
            "round": item["rounds"] + 1,
            "name": f"{_meta(db).get('run', 'c')}-{slug}",
            "round_cap_s": int(cap),
            "estimated_tokens": estimate,
            "remaining": mine,
            "reason": None,
        }
    return {"action": "stop", "remaining": left, "reason": "; ".join(reasons) or "queue empty"}


def reserve(args: argparse.Namespace) -> dict[str, Any]:
    db = _db(args.run)
    db.execute("BEGIN IMMEDIATE")
    try:
        _owner(db, args.owner)
        item = db.execute(
            "SELECT * FROM queue WHERE challenge_id = ?", (args.challenge,)
        ).fetchone()
        if item is None or item["stage"] != "run":
            raise CampaignError(f"{args.challenge} is not waiting for a round")
        if db.execute(
            "SELECT 1 FROM attempts WHERE challenge_id = ? AND status = 'reserved'",
            (args.challenge,),
        ).fetchone():
            raise CampaignError("an attempt is already reserved for this challenge")
        attempt = str(uuid.uuid4())
        estimate = _estimate(db, args.challenge)
        db.execute(
            "INSERT INTO attempts (attempt_id, challenge_id, round, status,"
            " reserved_tokens,"
            " reserved_at) VALUES (?, ?, ?, 'reserved', ?, ?)",
            (attempt, args.challenge, args.round, estimate, time.time()),
        )
        db.execute("COMMIT")
    except BaseException:
        db.execute("ROLLBACK")
        raise
    return {"attempt_id": attempt, "challenge_id": args.challenge, "round": args.round}


def _tokens(rec: dict[str, Any]) -> int | None:
    """Input + output tokens of one record (cached and reasoning are subsets: not added)."""
    t = rec.get("tokens") or {}
    if t.get("input_tokens") is None or t.get("output_tokens") is None:
        return None
    return int(t["input_tokens"]) + int(t["output_tokens"])


def _wall(rec: dict[str, Any]) -> float:
    from datetime import datetime

    try:
        start, end = datetime.fromisoformat(rec["started"]), datetime.fromisoformat(rec["ended"])
        return max(0.0, (end - start).total_seconds())
    except (KeyError, ValueError, TypeError):
        return 0.0


def record(args: argparse.Namespace) -> dict[str, Any]:
    db = _db(args.run)
    lines = Path(args.run_jsonl).read_text(encoding="utf-8").splitlines()
    inserted, repeated = [], []
    db.execute("BEGIN IMMEDIATE")
    try:
        _owner(db, args.owner)
        for raw in lines:
            try:
                rec = json.loads(raw)
            except json.JSONDecodeError:
                continue
            attempt, cid = rec.get("attempt_id"), rec.get("challenge_id")
            if not attempt or not isinstance(rec.get("round"), int):
                continue
            item = db.execute("SELECT * FROM queue WHERE challenge_id = ?", (cid,)).fetchone()
            if item is None:
                continue
            row = db.execute("SELECT * FROM attempts WHERE attempt_id = ?", (attempt,)).fetchone()
            if row is not None and row["status"] != "reserved":
                repeated.append(attempt)
                continue
            tokens, wall = _tokens(rec), _wall(rec)
            status = "completed" if tokens is not None else "unknown_usage"
            reserved = row["reserved_tokens"] if row else 0
            over = (
                tokens - reserved if tokens is not None and reserved and tokens > reserved else None
            )
            values = (status, tokens, wall, over, json.dumps(rec), time.time())
            if row is None:  # a retry the runner started itself: count it too
                db.execute(
                    "INSERT INTO attempts (attempt_id, challenge_id, round, status,"
                    " reserved_tokens,"
                    " tokens, wall_s, overshoot, record, reserved_at, completed_at)"
                    " VALUES (?, ?, ?, ?, 0, ?, ?, ?, ?, ?, ?)",
                    (
                        attempt,
                        cid,
                        rec["round"],
                        status,
                        tokens,
                        wall,
                        values[3],
                        values[4],
                        time.time(),
                        values[5],
                    ),
                )
            else:
                db.execute(
                    "UPDATE attempts SET status = ?, tokens = ?, wall_s = ?, overshoot = ?,"
                    " record = ?, completed_at = ? WHERE attempt_id = ?",
                    (*values, attempt),
                )
            progress = (rec.get("snapshot") or {}).get("progress")
            db.execute(
                "UPDATE queue SET rounds = MAX(rounds, ?), wall_s = wall_s + ?,"
                " tokens = tokens + ?,"
                " no_progress = CASE WHEN ? = 1 THEN 0 WHEN ? = 0 THEN no_progress + 1"
                " ELSE no_progress END WHERE challenge_id = ?",
                (rec["round"], wall, tokens or 0, progress is True, progress is False, cid),
            )
            m = _meta(db)
            _set(
                db,
                wall_used=m["wall_used"] + wall,
                tokens_used=m["tokens_used"] + (tokens or 0),
                max_turn_tokens=max(m.get("max_turn_tokens") or 0, tokens or 0),
            )
            inserted.append(attempt)
        db.execute("COMMIT")
    except BaseException:
        db.execute("ROLLBACK")
        raise
    _reconcile(db)
    return {"recorded": inserted, "repeated": repeated}


def advance(args: argparse.Namespace) -> dict[str, Any]:
    """Run the next port or check stage (lts port / lts check only; never submit)."""
    from . import lts_pipeline

    db = _db(args.run)
    _owner(db, args.owner)
    item = db.execute(
        "SELECT * FROM queue WHERE stage IN ('port', 'check') ORDER BY rank LIMIT 1"
    ).fetchone()
    if item is None:
        return {"advanced": None, "reason": "no port or check pending"}
    left = _remaining(db)["wall_s"]
    receipts = json.loads(item["receipts"])
    ns = argparse.Namespace(
        id=item["problem_id"],
        oma=args.oma,
        submission=None,
        skeleton=None,
        adapter=None,
        fc=None,
        confirm_drift=None,
        timeout=max(60, int(min(left, lts_pipeline.CHECK_TIMEOUT))),
    )
    try:
        if item["stage"] == "port":
            result = lts_pipeline.port(ns)
            stage = "check" if result["status"] == "ported" else "done"
            disposition = "ported" if stage == "check" else "needs_adapter"
        else:
            result = lts_pipeline.check(ns)
            stage = "done"
            disposition = "checked" if result["status"] == "accepted" else "check_failed"
    except lts_pipeline.PipelineError as e:
        result, stage, disposition = {"status": "failed", **e.fields}, "done", "port_failed"
    except Exception as e:  # e.g. a deadline kill: the stage stays resumable
        return {"advanced": item["stage"], "error": f"{type(e).__name__}: {e}", "resumable": True}
    receipts[item["stage"]] = {
        k: result.get(k) for k in ("status", "port_sha256", "reason", "log_path", "drift_class")
    }
    db.execute(
        "UPDATE queue SET stage = ?, disposition = ?, receipts = ? WHERE challenge_id = ?",
        (stage, disposition, json.dumps(receipts), item["challenge_id"]),
    )
    return {
        "advanced": item["stage"],
        "challenge_id": item["challenge_id"],
        "result": receipts[item["stage"]],
        "disposition": disposition,
    }


def status(run: str) -> dict[str, Any]:
    db = _db(run)
    m = _meta(db)
    queue = [
        {
            **{
                k: r[k]
                for k in (
                    "challenge_id",
                    "problem_id",
                    "rank",
                    "score",
                    "status",
                    "stage",
                    "disposition",
                    "rounds",
                    "wall_s",
                    "tokens",
                    "no_progress",
                )
            },
            "receipts": json.loads(r["receipts"]),
        }
        for r in db.execute("SELECT * FROM queue ORDER BY rank")
    ]
    attempts = [
        {
            k: r[k]
            for k in (
                "attempt_id",
                "challenge_id",
                "round",
                "status",
                "reserved_tokens",
                "tokens",
                "wall_s",
                "overshoot",
            )
        }
        for r in db.execute("SELECT * FROM attempts ORDER BY reserved_at")
    ]
    skipped = [dict(r) for r in db.execute("SELECT * FROM skipped")]
    totals = {
        "wall_used_s": round(m["wall_used"], 1),
        "tokens_used": m["tokens_used"],
        "remaining": _remaining(db),
    }
    return {
        "run_id": run,
        "budgets": m["budgets"],
        "totals": totals,
        "queue": queue,
        "attempts": attempts,
        "skipped": skipped,
    }


def main(argv: list[str]) -> None:
    parser = argparse.ArgumentParser(prog="lemmata-mcp campaign", description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    p = commands.add_parser("init")
    p.add_argument("run")
    p.add_argument("--targets", required=True)
    p.add_argument("--wall-s", type=float, required=True)
    p.add_argument("--tokens", type=int, required=True)
    p.add_argument("--per-problem-s", type=float, required=True)
    p.add_argument("--per-problem-tokens", type=int, required=True)
    p.add_argument("--triage-s", type=float, default=20)
    for name in ("claim", "reserve", "record", "advance"):
        q = commands.add_parser(name)
        q.add_argument("run")
        q.add_argument("--owner", required=True)
    commands.choices["claim"].add_argument("--force", action="store_true")
    commands.choices["reserve"].add_argument("--challenge", required=True)
    commands.choices["reserve"].add_argument("--round", type=int, required=True)
    commands.choices["record"].add_argument("--run-jsonl", required=True)
    commands.choices["advance"].add_argument("--oma", default=str(Path.home() / "oma"))
    for name in ("next", "status"):
        commands.add_parser(name).add_argument("run")
    args = parser.parse_args(argv)
    sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[union-attr]
    try:
        if args.command == "init":
            result = init(args)
            with closing(_db(args.run)) as db:
                _set(db, run=args.run)
        elif args.command == "claim":
            result = claim(args)
        elif args.command == "next":
            with closing(_db(args.run)) as db:
                result = next_action(db)
        elif args.command == "reserve":
            result = reserve(args)
        elif args.command == "record":
            result = record(args)
        elif args.command == "advance":
            result = advance(args)
        else:
            result = status(args.run)
    except (CampaignError, ValueError, OSError) as e:
        print(json.dumps({"error": str(e)}))
        sys.exit(1)
    print(json.dumps(result, ensure_ascii=False))
