"""`lemmata-mcp goals ...`: goal-tree state for a round runner (operator side, read-mostly).

goals show <problem>                                    goal_tree JSON
goals snapshot <problem> --round N --phase begin|end [--thread ID]
                                                        one JSON line (stats, progress, verdict)
goals prompt <problem> --round N [--template FILE]      the next round's prompt (UTF-8)
goals prompt <problem> --round N --brief                compact handoff, at most 8 KiB UTF-8
goals prompt <problem> --learn                          the Learn-page explanation prompt
goals record-attempt <problem> --round N --log LOG --attempt-id ID [--timings FILE]
                                                        dead ends + stall from a round log
goals stories <problem> [--out FILE]                    Story Mode summaries (one JSON line);
                                                        --out also writes the checkpoint file
goals cheap <problem> [--round N]                       cheap pass on the open leaves before a
                                                        round (one JSON line; cheap_pass.py)
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from contextlib import closing
from pathlib import Path
from typing import Any

from . import board, cheap_pass, story, telemetry, verdict_server

DEFAULT_TEMPLATE = """\
Round {round} on challenge {problem}. Frozen statement unchanged; same certificate rules.

Open goals (`whiteboard.goal_tree` has the full tree):
{open_leaves}

Flagged in the previous round:
{flagged}

Stats: {stats}

Tried so far (newest first; `whiteboard.read` with `lemma_id` for details):
{tried}

Cheap pass before this round (tactic sweep, z3, small-value search; do not repeat it):
{cheap}
{stall}
This round must close or refute an open goal, or split one into ≥2 cases each with a weaken \
proof (`goal_split` with `weaken_proofs`). A single-child equivalent reduction counts as no \
progress, and the run stops after repeated no-progress rounds.

End with `submit_verdict` (UNRESOLVED citing goal ids, or PROVED/DISPROVED from \
`goal_certificate`).
"""

LEARN_PROMPT = """\
The run on challenge {problem} has stopped. Write the explanation for its Learn page.

No tool calls except `whiteboard.goal_tree` (problem {problem}). Do not call `submit_verdict`.

Write for a strong undergraduate, in Markdown with LaTeX math between `$...$` (inline) and \
`$$...$$` (display); use `lean` code blocks for Lean. Sections, in order:
1. Background and definitions the statement needs.
2. Why the problem is hard (or, if it fell quickly, what made it tractable).
3. A top-down walk through the goal tree. For each goal, give the idea of the Lean-checked step \
that closed, refuted or split it, and cite its goal id and lemma ids. Say which splits were \
flagged as restatements or strengthenings and why they did not count as progress.
4. What remains open, stated plainly. If the verdict is PROVED or DISPROVED, say what the \
certificate consists of.

Your final message is the page text itself: the explanation only, no preface.
"""

FLAG_ADVICE = {
    "restatement": "this was a restatement: do not reduce this goal to an equivalent single "
    "leaf again",
    "strengthening": "this single child may be harder than its parent: prefer a case split "
    "with weaken proofs",
}


def latest_verdict(problem: str) -> dict[str, Any] | None:
    """The latest accepted PROVED/DISPROVED submission for the challenge, if any."""
    with closing(verdict_server.connect()) as db:
        row = db.execute(
            "SELECT verdict, accepted, reason FROM submissions WHERE challenge_id = ?"
            " AND accepted = 1 AND verdict IN ('PROVED', 'DISPROVED') ORDER BY id DESC LIMIT 1",
            (problem,),
        ).fetchone()
    return {**dict(row), "accepted": bool(row["accepted"])} if row else None


def snapshot(problem: str, round_: int, phase: str, thread_id: str | None) -> dict[str, Any]:
    verdict_server._challenge(problem)  # a frozen challenge, or ValueError
    return {**board.snapshot(problem, round_, phase, thread_id), "verdict": latest_verdict(problem)}


def prompt(problem: str, round_: int, template: str) -> str:
    verdict_server._challenge(problem)
    tree = board.goal_tree(problem)
    nodes: dict[int, dict[str, Any]] = {}

    def index(node: dict[str, Any]) -> None:
        nodes[node["id"]] = node
        for child in node.get("split", {}).get("children", []):
            index(child)

    if tree["root"]:
        index(tree["root"])
    leaves = [
        f"- goal {g['id']}: {g['informal'] or '(no informal text)'} :: `{g['statement']}`"
        for g in (nodes[i] for i in tree["open_leaf_ids"])
    ]
    flagged = [
        f"- goal {f['goal_id']} ({f['flag']}): {f['informal'] or ''} :: "
        f"{FLAG_ADVICE.get(f['flag'], f['flag'])}"
        for f in board.flagged_goals(problem, round_ - 1)
    ]
    if tree["root"] is None:
        leaves = ["- the root `Claim` (created by the first goal_tree or goal_* call)"]
    stats = ", ".join(f"{key.replace('_', ' ')} {value}" for key, value in tree["stats"].items())
    return template.format(
        problem=problem,
        round=round_,
        tree=json.dumps(tree, ensure_ascii=False),
        open_leaves="\n".join(leaves) or "(none)",
        flagged="\n".join(flagged) or "(none)",
        stats=stats,
        tried="\n".join(tried_lines(problem)) or "(none)",
        cheap="\n".join(cheap_pass.prompt_lines(problem, round_)) or "(none)",
        stall=stall_advice(problem, round_, nodes),
    )


def _short(text: Any, limit: int) -> str:
    text = " ".join(str(text or "").split())
    return text if len(text) <= limit else text[: max(0, limit - 1)] + "…"


def tried_lines(problem: str, limit: int = 5, chars: int = 160) -> list[str]:
    out = []
    for t in board.tried_so_far(problem, limit):
        if t["kind"] == "dead_end":
            target = f"lemma {t['lemma_id']}" if t["lemma_id"] is not None else "goal"
            tactics = ", ".join(map(str, t["tactics"][:6])) or "?"
            out.append(
                f"- dead end {t['id']} ({target}, {t['owner'] or 'worker'}): "
                f"`{_short(t['goal'], chars)}`; tried {tactics}; {t['outcome']}"
            )
        else:
            bounds = _short(json.dumps(t["bounds"], ensure_ascii=False), chars)
            out.append(
                f"- coverage {t['id']} ({t['generator']}, {t['outcome']}): {bounds}; bounded "
                "evidence only, not a proof of a universal goal"
            )
    return out


def stall_advice(problem: str, round_: int, nodes: dict[int, dict[str, Any]]) -> str:
    """Advice for the next prompt when the previous round's last attempt stalled."""
    attempt = board.last_attempt(problem, round_ - 1) if round_ > 1 else None
    if not attempt or not attempt["stalled"]:
        return ""
    gid = attempt["stall_goal_id"]
    goal = nodes.get(gid) if gid is not None else None
    if goal is None or goal["status"] != "open":
        gid, goal = next(((i, n) for i, n in nodes.items() if n["status"] == "open"), (None, None))
    where = f"goal {gid} (`{_short(goal['statement'], 200)}`)" if goal else "the open goals"
    approach = "; ".join(
        a if isinstance(a, str) else json.dumps(a, ensure_ascii=False)
        for a in attempt["approach"][:6]
    )
    return (
        f"\nStall: round {round_ - 1} made {attempt['calls_since_progress']} tool calls without "
        f"a goal-tree transition, working on {where} with {approach or 'unrecorded tools'}. "
        "More bounded or finite cases will not close it. State and prove a lemma uniform in the "
        f"parameter (valid for every value, not up to a bound), then split or close "
        f"{f'goal {gid}' if gid is not None else 'the goal'} with it.\n"
    )


# --- round-runner ingestion (F.6) ---------------------------------------------------------

GOAL_TOOLS = ("goal_split", "goal_close", "goal_refute")
BOUNDED_TOOLS = ("enumerate", "graph_search", "sat_solve", "certificate_table")
OUTCOME = {"timeout": "timed_out", "transport": "error"}


def ingest_attempt(
    problem: str,
    round_: int,
    log: Path,
    attempt_id: str,
    timings: Path | None = None,
    stall_calls: int = telemetry.DEFAULT_STALL_CALLS,
) -> dict[str, Any]:
    """Record attributable failed attempts of one launch as dead ends (owner round-runner,
    deduplicated by problem/attempt/group) and the launch's stall state. Failures without a
    goal or lemma id (or an explicit goal in the result), and failures on goals the attempt
    closed later, are skipped. Finite successes are bounded evidence (coverage), never
    refutations."""
    verdict_server._challenge(problem)
    tele = telemetry.parse_attempt(
        log, timings, stall_calls=stall_calls, keep_items=True, attempt_id=attempt_id
    )
    calls = tele.pop("_calls")
    db = board.connect()
    goals = {
        r["id"]: dict(r) for r in db.execute("SELECT * FROM goals WHERE problem = ?", (problem,))
    }
    resolved_later: set[int] = set()
    groups: dict[str, dict[str, Any]] = {}
    skipped: list[dict[str, Any]] = []
    bounded: list[dict[str, Any]] = []
    for call in calls:
        args, data, tool = call["_args"], call.get("_data"), call["tool"]
        if call["status"] == "ok" and isinstance(data, dict) and call["server"] == "lean":
            for key in ("closed", "refuted"):
                if tool in GOAL_TOOLS and isinstance(data.get(key), list):
                    resolved_later.update(g for g in data[key] if isinstance(g, int))
        if call["status"] == "ok" and call["server"] == "compute" and tool in BOUNDED_TOOLS:
            if (
                isinstance(data, dict)
                and data.get("outcome") == "no_witness_in_domain"
                and data.get("coverage_id") is None
                and args.get("problem") in (None, problem)
            ):
                bounded.append(call)
            continue
        if call["status"] != "error":
            continue
        outcome = OUTCOME.get(call["error_class"] or "", "failed")
        goal_text = lemma_id = goal_id = None
        tactics = [f"{call['server']}.{tool}"]
        if call["server"] == "lean" and tool in GOAL_TOOLS:
            if args.get("problem") != problem or not isinstance(args.get("goal_id"), int):
                skipped.append({"item_ids": [call["id"]], "reason": "no goal id for this problem"})
                continue
            goal_id = args["goal_id"]
            if goal_id not in goals:
                skipped.append({"item_ids": [call["id"]], "reason": "unknown goal id"})
                continue
            goal_text = goals[goal_id]["lean_statement"]
        elif call["server"] == "lean" and tool == "register_lemma":
            row = None
            if isinstance(args.get("lemma_id"), int):
                row = db.execute(
                    "SELECT id, problem, statement, lean_statement FROM lemmas WHERE id = ?",
                    (args["lemma_id"],),
                ).fetchone()
            elif isinstance(args.get("name"), str) and args.get("problem") == problem:
                rows = db.execute(
                    "SELECT id, problem, statement, lean_statement FROM lemmas"
                    " WHERE problem = ? AND name = ?",
                    (problem, args["name"]),
                ).fetchall()
                row = rows[0] if len(rows) == 1 else None
            if row is None or row["problem"] != problem:
                skipped.append({"item_ids": [call["id"]], "reason": "ambiguous lemma linkage"})
                continue
            lemma_id = row["id"]
            goal_text = row["lean_statement"] or row["statement"]
        elif call["server"] == "lean" and tool == "portfolio" and isinstance(data, dict):
            if not data.get("goal"):
                skipped.append({"item_ids": [call["id"]], "reason": "no explicit goal"})
                continue
            goal_text = data["goal"]
            tried = [r.get("tactic") for r in data.get("results") or [] if isinstance(r, dict)]
            tactics += [t for t in tried if isinstance(t, str)][:8]
            if tried and all(
                isinstance(r, dict) and r.get("outcome") == "timed_out" for r in data["results"]
            ):
                outcome = "timed_out"
        else:
            skipped.append({"item_ids": [call["id"]], "reason": "not attributable to a goal"})
            continue
        key = f"{tool}:{goal_id if goal_id is not None else ''}:{lemma_id or ''}:" + (
            board.goal_hash(goal_text) if goal_id is None and lemma_id is None else ""
        )
        group = groups.setdefault(
            key,
            {
                "goal": goal_text,
                "goal_id": goal_id,
                "lemma_id": lemma_id,
                "tactics": [],
                "item_ids": [],
                "outcomes": [],
                "budget": {},
            },
        )
        group["item_ids"].append(call["id"])
        group["outcomes"].append(outcome)
        group["tactics"] += [t for t in tactics if t not in group["tactics"]]
        if isinstance(args.get("timeout_s"), int):
            group["budget"]["timeout_s"] = args["timeout_s"]

    inserted: list[int] = []
    coverage_ids: list[int] = []
    stall = tele["stats"]["stall"]
    db.execute("BEGIN IMMEDIATE")
    try:
        for key, group in groups.items():
            gid = group["goal_id"]
            current = goals.get(gid, {}).get("status") if gid is not None else None
            if gid is not None and (gid in resolved_later or current in ("closed", "refuted")):
                skipped.append({"item_ids": group["item_ids"], "reason": "goal closed later"})
                continue
            outcomes = group["outcomes"]
            outcome = (
                "timed_out"
                if all(o == "timed_out" for o in outcomes)
                else ("error" if all(o == "error" for o in outcomes) else "failed")
            )
            note = (
                f"round {round_}, attempt {attempt_id}, log items "
                f"{', '.join(group['item_ids'])}" + (f", goal {gid}" if gid is not None else "")
            )
            row_id = board.insert_dead_end(
                db,
                problem,
                group["goal"],
                group["tactics"],
                outcome,
                {**group["budget"], "calls": len(group["item_ids"])},
                None,
                group["lemma_id"],
                note,
                board.ROUND_RUNNER,
                {"attempt_id": attempt_id, "item_ids": group["item_ids"], "group_key": key},
            )
            if row_id is None:
                skipped.append({"item_ids": group["item_ids"], "reason": "already recorded"})
            else:
                inserted.append(row_id)
        for call in bounded:
            artifact = f"attempt:{attempt_id}:{call['id']}"
            if db.execute("SELECT 1 FROM coverage WHERE artifact = ?", (artifact,)).fetchone():
                continue
            args = call["_args"]
            bounds = {
                k: args[k]
                for k in ("max_bound", "n", "variables", "geng_flags", "field_bits", "chunk_rows")
                if k in args
            }
            cur = db.execute(
                "INSERT INTO coverage (problem, lemma_id, generator, generator_version, bounds,"
                " shard, symmetry, outcome, reached, witness, artifact, owner, created_at)"
                " VALUES (?, NULL, ?, ?, ?, ?, '[]', 'no_witness_in_domain', NULL, NULL, ?, ?, ?)",
                (
                    problem,
                    call["tool"],
                    "round-log",
                    json.dumps({**bounds, "bounded_evidence": True}),
                    json.dumps({"index": 0, "count": 1}),
                    artifact,
                    board.ROUND_RUNNER,
                    time.time(),
                ),
            )
            coverage_ids.append(int(cur.lastrowid or 0))
        focus = stall["focus_goal_ids"]
        stall_goal = next((g for g in focus if goals.get(g, {}).get("status") == "open"), None)
        board.record_attempt_stall(
            db,
            attempt_id,
            problem,
            round_,
            stall["stalled"],
            stall["calls_since_progress"],
            stall_goal,
            [*stall["approach"], *stall["bounds"]],
        )
        db.execute("COMMIT")
    except BaseException:
        db.execute("ROLLBACK")
        raise
    finally:
        db.close()
    return {
        "inserted_ids": inserted,
        "coverage_ids": coverage_ids,
        "skipped": skipped,
        "stalled": stall["stalled"],
        "calls_since_progress": stall["calls_since_progress"],
    }


# --- brief handoff (F.8) --------------------------------------------------------------------

BRIEF_BYTES = 8 * 1024


def _active_lemma_ids(tree: dict[str, Any], nodes: dict[int, dict[str, Any]]) -> list[int]:
    """Lemmas the open goals stand on: the split and weaken lemmas on each open leaf's path
    to the root, nearest first."""
    db = board.connect()
    out: dict[int, None] = {}
    for leaf in tree["open_leaf_ids"]:
        current = leaf
        while current is not None:
            row = db.execute(
                "SELECT parent_id, split_id FROM goals WHERE id = ?", (current,)
            ).fetchone()
            if row is None or row["split_id"] is None:
                break
            split = db.execute(
                "SELECT lemma_id, weaken_lemma_ids FROM goal_splits WHERE id = ?",
                (row["split_id"],),
            ).fetchone()
            out[split["lemma_id"]] = None
            for weak in json.loads(split["weaken_lemma_ids"]):
                if weak is not None:
                    out[weak] = None
            current = row["parent_id"]
    return list(out)


def brief(problem: str, round_: int) -> str:
    """The compact handoff: frozen claim, root state, live leaves with parents, recent proved
    lemmas (those the open goals stand on first), recent tries and stall advice. At most
    BRIEF_BYTES of UTF-8; ids survive every cut and omitted counts say what was dropped."""
    c = verdict_server._challenge(problem)
    tree = board.goal_tree(problem)
    nodes: dict[int, dict[str, Any]] = {}

    def index(node: dict[str, Any]) -> None:
        nodes[node["id"]] = node
        for child in node.get("split", {}).get("children", []):
            index(child)

    if tree["root"]:
        index(tree["root"])
    db = board.connect()
    parents = {
        r["id"]: r["parent_id"]
        for r in db.execute("SELECT id, parent_id FROM goals WHERE problem = ?", (problem,))
    }
    active = _active_lemma_ids(tree, nodes)
    proved = {
        r["id"]: r["name"]
        for r in db.execute(
            "SELECT id, name FROM lemmas WHERE problem = ? AND status = 'proved'"
            " ORDER BY updated_at DESC, id DESC",
            (problem,),
        )
    }
    lemma_ids = [i for i in active if i in proved] + [i for i in proved if i not in active]
    leaf_ids = tree["open_leaf_ids"]
    digest = verdict_server.content_sha256(c)
    root = tree["root"]
    stats = ", ".join(f"{k.replace('_', ' ')} {v}" for k, v in tree["stats"].items())

    def render(chars: int, claim_chars: int, max_ids: int) -> str:
        shown = leaf_ids[:max_ids]
        lines = [
            f"Round {round_} on challenge {problem} (brief handoff). Frozen statement "
            "unchanged; same certificate rules.",
            f"Frozen claim (content_sha256 {digest}): `{_short(c['claim'], claim_chars)}`",
            f"Root goal: {f'goal {root["id"]}, {root["status"]}' if root else 'not created'}"
            f"; {stats}",
            "Live open leaves (id <- parent): "
            + (", ".join(f"{g} <- {parents.get(g)}" for g in shown) or "(none)")
            + (f" (+{len(leaf_ids) - len(shown)} more)" if len(leaf_ids) > len(shown) else ""),
        ]
        if chars:
            for g in leaf_ids[:8]:
                n = nodes[g]
                lines.append(
                    f"- goal {g}: {_short(n['informal'] or '', chars)} :: "
                    f"`{_short(n['statement'], chars)}`"
                )
        if len(leaf_ids) > 8 and chars:
            lines.append(f"({len(leaf_ids) - 8} more leaf summaries omitted)")
        picked = lemma_ids[:8]
        lines.append(
            "Proved lemmas (use_lemmas ids; those the open goals stand on first): "
            + (", ".join(f"{i} {_short(proved[i], 60)}" for i in picked) or "(none)")
            + (f" (+{len(lemma_ids) - len(picked)} more)" if len(lemma_ids) > len(picked) else "")
        )
        tried = tried_lines(problem, 5, chars or 40)
        lines.append("Tried so far:")
        lines += tried or ["(none)"]
        if cheap := cheap_pass.prompt_lines(problem, round_)[: 8 if chars else 3]:
            lines.append("Cheap pass before this round (do not repeat it):")
            lines += [_short(line, chars * 2 or 120) for line in cheap]
        if advice := stall_advice(problem, round_, nodes).strip():
            lines.append(advice)
        lines.append(
            "Retrieve detail by id: whiteboard.goal_tree(problem) for the full tree, "
            "whiteboard.read(problem, compact=true) or read(problem, lemma_id=ID), "
            f"verdict.get_challenge({problem}, compact=true, known_hash={digest[:12]}…) on "
            "re-reads (the full hash is above)."
        )
        lines.append(
            "This round must close or refute an open goal, or split one into ≥2 cases each with "
            "a weaken proof. End with `submit_verdict`."
        )
        return "\n".join(lines) + "\n"

    for chars, claim_chars, max_ids in (
        (200, 1500, 400),
        (120, 800, 200),
        (60, 400, 120),
        (0, 200, 60),
        (0, 100, 20),
    ):
        text = render(chars, claim_chars, max_ids)
        if len(text.encode("utf-8")) <= BRIEF_BYTES:
            return text
    data = text.encode("utf-8")[: BRIEF_BYTES - 64]
    return data.decode("utf-8", errors="ignore") + "\n(handoff cut at 8 KiB; read goal_tree)\n"


def main(argv: list[str]) -> None:
    parser = argparse.ArgumentParser(prog="lemmata-mcp goals")
    commands = parser.add_subparsers(dest="command", required=True)
    show = commands.add_parser("show")
    show.add_argument("problem")
    snap = commands.add_parser("snapshot")
    snap.add_argument("problem")
    snap.add_argument("--round", type=int, required=True)
    snap.add_argument("--phase", choices=board.ROUND_PHASES, required=True)
    snap.add_argument("--thread")
    text = commands.add_parser("prompt")
    text.add_argument("problem")
    text.add_argument("--round", type=int)
    text.add_argument("--template", type=Path)
    text.add_argument("--learn", action="store_true", help="the Learn-page explanation prompt")
    text.add_argument("--brief", action="store_true", help="compact handoff, at most 8 KiB")
    record = commands.add_parser("record-attempt")
    record.add_argument("problem")
    record.add_argument("--round", type=int, required=True)
    record.add_argument("--log", type=Path, required=True)
    record.add_argument("--attempt-id", required=True)
    record.add_argument("--timings", type=Path)
    record.add_argument("--stall-calls", type=int, default=telemetry.DEFAULT_STALL_CALLS)
    cheap = commands.add_parser("cheap")
    cheap.add_argument("problem")
    cheap.add_argument("--round", type=int)
    tales = commands.add_parser("stories")
    tales.add_argument("problem")
    tales.add_argument("--out", type=Path, help="write <Name>-stories.json atomically")
    args = parser.parse_args(argv)
    if args.command == "prompt" and not args.learn and args.round is None:
        parser.error("prompt needs --round N (or --learn)")
    sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[union-attr]
    try:
        if args.command == "record-attempt":
            result = ingest_attempt(
                args.problem,
                args.round,
                args.log,
                args.attempt_id,
                args.timings,
                args.stall_calls,
            )
            print(json.dumps(result, ensure_ascii=False))
        elif args.command == "cheap":
            print(json.dumps(cheap_pass.run(args.problem, args.round), ensure_ascii=False))
        elif args.command == "stories":
            verdict_server._challenge(args.problem)
            if args.out:
                result = story.export(args.problem, args.out)
            else:
                result = {"stories": [story.summary(d) for d in story.stories(args.problem)]}
            print(json.dumps(result, ensure_ascii=False))
        elif args.command == "show":
            verdict_server._challenge(args.problem)
            print(json.dumps(board.goal_tree(args.problem), ensure_ascii=False, indent=1))
        elif args.command == "snapshot":
            result = snapshot(args.problem, args.round, args.phase, args.thread)
            print(json.dumps(result, ensure_ascii=False))
        elif args.learn:
            verdict_server._challenge(args.problem)
            sys.stdout.write(LEARN_PROMPT.format(problem=args.problem))
        elif args.brief:
            sys.stdout.write(brief(args.problem, args.round))
        else:
            template = (
                args.template.read_text(encoding="utf-8") if args.template else DEFAULT_TEMPLATE
            )
            sys.stdout.write(prompt(args.problem, args.round, template))
    except (ValueError, OSError) as e:
        sys.exit(f"lemmata-mcp goals: {e}")
