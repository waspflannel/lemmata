"""`lemmata-mcp telemetry LOG [--timings FILE] [--attempt N] [--stall-calls N]`: one JSON
object describing one launch attempt of a round log (operator side, read-only).

A round log holds every launch of a round (retries append after a `ROUND_LAUNCH` marker);
the last launch is reported unless `--attempt` picks one (1-based). Tool calls are paired by
MCP item id inside that launch. Clock times come only from the runner's timings sidecar
(`rounds.ps1` writes it while the launch runs, sampling at <= 100 ms); historical logs have
none, so their latencies are null. Nothing here is a verdict or a progress decision:
board.snapshot stays authoritative for stopping.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from datetime import datetime
from pathlib import Path
from typing import Any

MARKER = re.compile(r"^===== (?:ROUND|LEARN)_LAUNCH\b(?P<rest>.*?)=====\s*$")
ATTEMPT = re.compile(r"\bATTEMPT=([0-9a-fA-F-]{36})\b")
MODE = re.compile(r"\bMODE=(\w+)\b")
LOCAL_TIME = re.compile(r"(\d{4})-(\d\d)-(\d\d)\s+(\d{1,2}):(\d\d):(\d\d)(?:[.,](\d+))?")
TOKEN_KEYS = (
    "input_tokens",
    "cached_input_tokens",
    "cache_write_input_tokens",
    "output_tokens",
    "reasoning_output_tokens",
)
LEAN_SERVERS = ("lean", "lean_lsp")
ERROR_CLASSES = (
    "transport",
    "lean_elaboration",
    "sorry_axiom",
    "timeout",
    "negative_outcome",
    "unknown",
)
# Tool results that mean a goal-tree transition happened (ids returned by the lean server).
DEFAULT_STALL_CALLS = 12


def split_launches(lines: list[str]) -> list[dict[str, Any]]:
    """Launch blocks of a round log: marker text and the lines after it. Lines before the
    first marker (a log written by hand) form one unmarked launch."""
    launches: list[dict[str, Any]] = []
    for line in lines:
        if match := MARKER.match(line.strip()):
            rest = match.group("rest")
            attempt = ATTEMPT.search(rest)
            mode = MODE.search(rest)
            launches.append(
                {
                    "marker": line.strip(),
                    "attempt_id": attempt.group(1).lower() if attempt else None,
                    "session_mode": mode.group(1) if mode else None,
                    "lines": [],
                }
            )
        else:
            if not launches:
                launches.append(
                    {"marker": None, "attempt_id": None, "session_mode": None, "lines": []}
                )
            launches[-1]["lines"].append(line)
    return launches


def _local_time(text: str | None) -> datetime | None:
    if not text or not (m := LOCAL_TIME.search(text)):
        return None
    y, mo, d, h, mi, s, frac = m.groups()
    micro = int((frac or "0")[:6].ljust(6, "0"))
    return datetime(int(y), int(mo), int(d), int(h), int(mi), int(s), micro)


def decode_result(item: dict[str, Any]) -> Any:
    """structured_content, else the JSON in the first text content block, else None."""
    result = item.get("result")
    if not isinstance(result, dict):
        return None
    if result.get("structured_content") is not None:
        sc = result["structured_content"]
        # FastMCP wraps list results as {"result": [...]}.
        return sc["result"] if isinstance(sc, dict) and set(sc) == {"result"} else sc
    for block in result.get("content") or []:
        if isinstance(block, dict) and block.get("type") == "text":
            try:
                return json.loads(block.get("text") or "")
            except (json.JSONDecodeError, TypeError):
                return None
    return None


def _result_text(item: dict[str, Any]) -> str:
    result = item.get("result")
    if not isinstance(result, dict):
        return ""
    return " ".join(
        str(b.get("text", ""))
        for b in result.get("content") or []
        if isinstance(b, dict) and b.get("type") == "text"
    )


def _check_class(check: Any) -> str | None:
    """Error class of a lean `check`-shaped result, or None if it is clean."""
    if not isinstance(check, dict):
        return None
    if check.get("timeout"):
        return "timeout"
    if check.get("errors"):
        return "lean_elaboration"
    if check.get("sorries") or check.get("nonstandard_axioms"):
        return "sorry_axiom"
    if isinstance(check.get("axioms"), dict) and None in check["axioms"].values():
        return "sorry_axiom"
    if check.get("ok") is False:
        return "lean_elaboration" if check.get("error") else "unknown"
    return None


def classify(item: dict[str, Any]) -> tuple[str, str | None]:
    """(status, error_class) of a completed tool call item. status: ok | error."""
    if item.get("error") is not None:
        text = json.dumps(item["error"]).lower()
        return "error", "timeout" if "timed out" in text or "timeout" in text else "transport"
    text = _result_text(item)
    if item.get("status") == "failed" or text.startswith("Error executing tool"):
        low = text.lower()
        if "timed out" in low or "timeout" in low:
            return "error", "timeout"
        return "error", "negative_outcome" if text else "unknown"
    data = decode_result(item)
    if not isinstance(data, dict):
        return "ok", None
    if data.get("timeout") or (isinstance(data.get("error"), str) and "timed out" in data["error"]):
        return "error", "timeout"
    reason = str(data.get("reason") or "")
    if "forbidden in a certificate" in reason or "LeanCert native" in reason:
        return "error", "sorry_axiom"
    if (cls := _check_class(data)) is not None:
        return "error", cls
    nested = data.get("check")
    negative = any(
        data.get(key) is False for key in ("registered", "accepted", "split", "passed", "fixed")
    ) or any(data.get(key) == [] and "reason" in data for key in ("closed", "refuted"))
    if negative:
        return "error", _check_class(nested) or "negative_outcome"
    if data.get("error"):
        return "error", "unknown"
    return "ok", None


def load_timings(path: Path | None, attempt_id: str | None) -> dict[tuple[str, str], dict]:
    """(item id, phase) -> first sidecar record for this attempt. Malformed lines skipped."""
    out: dict[tuple[str, str], dict] = {}
    if path is None or attempt_id is None or not path.exists():
        return out
    for raw in path.read_text(encoding="utf-8", errors="replace").splitlines():
        try:
            rec = json.loads(raw)
        except json.JSONDecodeError:
            continue
        if not isinstance(rec, dict) or str(rec.get("a", "")).lower() != attempt_id:
            continue
        key = (str(rec.get("id")), str(rec.get("p")))
        out.setdefault(key, rec)
    return out


def _union_seconds(intervals: list[tuple[float, float]]) -> float:
    total, end = 0.0, None
    for lo, hi in sorted(intervals):
        if end is None or lo > end:
            total += hi - lo
            end = hi
        elif hi > end:
            total += hi - end
            end = hi
    return total / 1000.0


def _goal_ids(args: dict[str, Any]) -> list[int]:
    out = []
    for key in ("goal_id", "lemma_id"):
        if isinstance(args.get(key), int):
            out.append(args[key])
    return out


def transition(call: dict[str, Any]) -> bool | None:
    """Did this completed call make a verified goal-tree transition? None: not a goal tool
    or undecodable. Reads, failed tactics and flagged single-child reductions earn nothing."""
    if call["server"] != "lean" or not call["tool"].startswith("goal_"):
        return None
    data = call.get("_data")
    if not isinstance(data, dict):
        return None
    if call["tool"] == "goal_split":
        return bool(data.get("split") and data.get("progress"))
    if call["tool"] == "goal_close":
        return bool(data.get("closed"))
    if call["tool"] == "goal_refute":
        return bool(data.get("refuted") or data.get("reopened"))
    return False


def parse_attempt(
    log: Path,
    timings: Path | None = None,
    attempt: int | None = None,
    stall_calls: int = DEFAULT_STALL_CALLS,
    keep_items: bool = False,
    attempt_id: str | None = None,
) -> dict[str, Any]:
    """One launch of `log`: the last, the 1-based `attempt`, or the one whose marker carries
    `attempt_id` (the last launch when no marker carries ids, as in historical logs)."""
    raw = log.read_bytes().decode("utf-8", errors="replace")
    launches = split_launches(raw.splitlines())
    if not launches:
        raise ValueError(f"{log}: no launch found")
    index = len(launches) if attempt is None else attempt
    if attempt_id is not None:
        ids = [launch["attempt_id"] for launch in launches]
        if attempt_id.lower() in ids:
            index = ids.index(attempt_id.lower()) + 1
        elif any(ids):
            raise ValueError(f"{log}: no launch with attempt id {attempt_id}")
    if not 1 <= index <= len(launches):
        raise ValueError(f"{log}: attempt {attempt} out of range 1..{len(launches)}")
    launch = launches[index - 1]
    times = load_timings(timings, launch["attempt_id"])

    thread_id, tokens, usage_events = None, dict.fromkeys(TOKEN_KEYS), 0
    calls: dict[str, dict[str, Any]] = {}
    order: list[str] = []
    end_text, killed, exit_code = None, False, None
    for line in launch["lines"]:
        stripped = line.strip()
        if stripped.startswith("ROUND_EXIT_CODE="):
            end_text = stripped
            if m := re.match(r"ROUND_EXIT_CODE=(-?\d+)", stripped):
                exit_code = int(m.group(1))
            continue
        if stripped.startswith("ROUND_KILLED"):
            killed = True
            continue
        if not stripped.startswith("{"):
            continue
        try:
            event = json.loads(stripped)
        except json.JSONDecodeError:
            continue
        if not isinstance(event, dict):
            continue
        kind = event.get("type")
        if kind == "thread.started" and thread_id is None:
            thread_id = event.get("thread_id")
        elif kind == "turn.completed":
            usage = event.get("usage")
            if isinstance(usage, dict):
                usage_events += 1
                for key in TOKEN_KEYS:
                    if isinstance(usage.get(key), int):
                        tokens[key] = (tokens[key] or 0) + usage[key]
        elif kind in ("item.started", "item.completed"):
            item = event.get("item")
            if not isinstance(item, dict) or item.get("type") != "mcp_tool_call":
                continue  # `error`, reasoning and message items are not tool calls
            item_id = str(item.get("id"))
            call = calls.get(item_id)
            if call is None:
                call = {
                    "id": item_id,
                    "server": str(item.get("server")),
                    "tool": str(item.get("tool")),
                    "status": "unfinished",
                    "error_class": None,
                    "_args": item.get("arguments")
                    if isinstance(item.get("arguments"), dict)
                    else {},
                }
                calls[item_id] = call
                order.append(item_id)
            if kind == "item.completed" and call["status"] == "unfinished":
                call["status"], call["error_class"] = classify(item)
                call["_data"] = decode_result(item)
                if keep_items:
                    call["_item"] = item

    # Clock data (sidecar only).
    intervals: list[tuple[float, float]] = []
    lean_ms = 0.0
    complete = bool(times) and bool(calls)
    out_calls = []
    for item_id in order:
        call = calls[item_id]
        start, end = times.get((item_id, "started")), times.get((item_id, "completed"))
        elapsed = None
        if start and end and isinstance(start.get("ms"), (int, float)):
            elapsed = max(0.0, float(end["ms"]) - float(start["ms"]))
            intervals.append((float(start["ms"]), float(end["ms"])))
            if call["server"] in LEAN_SERVERS:
                lean_ms += elapsed
        elif call["status"] != "unfinished" or not start:
            complete = False
        out_calls.append(
            {
                "id": item_id,
                "server": call["server"],
                "tool": call["tool"],
                "start_utc": start.get("utc") if start else None,
                "end_utc": end.get("utc") if end else None,
                "elapsed_ms": None if elapsed is None else round(elapsed, 1),
                "status": call["status"],
                "error_class": call["error_class"],
            }
        )

    start_rec, end_rec = times.get(("launch", "started")), times.get(("launch", "completed"))
    wall = None
    if start_rec and end_rec:
        wall = round((float(end_rec["ms"]) - float(start_rec["ms"])) / 1000.0, 3)
    else:
        begin_local = _local_time(launch["marker"])
        end_local = _local_time(end_text)
        if begin_local and end_local and end_local >= begin_local:
            wall = round((end_local - begin_local).total_seconds(), 3)
        complete = False
    busy = round(_union_seconds(intervals), 3) if intervals else (0.0 if complete else None)

    by_tool: dict[str, dict[str, int]] = {}
    errors: Counter[str] = Counter()
    for call in out_calls:
        entry = by_tool.setdefault(
            f"{call['server']}.{call['tool']}", {"started": 0, "completed": 0, "errors": 0}
        )
        entry["started"] += 1
        if call["status"] != "unfinished":
            entry["completed"] += 1
        if call["status"] == "error":
            entry["errors"] += 1
            errors[call["error_class"] or "unknown"] += 1

    # Stall: completed calls since the last verified goal-tree transition.
    since, undecodable, last_progress = 0, False, None
    focus: Counter[int] = Counter()
    approach: Counter[str] = Counter()
    bounds: list[dict[str, Any]] = []
    for item_id in order:
        call = calls[item_id]
        if call["status"] == "unfinished":
            continue
        if call["server"] == "whiteboard" and call["tool"] in ("story_record", "proof_gap"):
            continue
        moved = transition(call)
        if call["server"] == "lean" and call["tool"].startswith("goal_") and moved is None:
            undecodable = True
        if moved:
            since, last_progress = 0, item_id
            focus.clear()
            approach.clear()
            bounds.clear()
            continue
        since += 1
        args = call["_args"]
        for gid in _goal_ids(args) if call["tool"].startswith("goal_") else []:
            focus[gid] += 1
        approach[f"{call['server']}.{call['tool']}"] += 1
        picked = {
            k: args[k]
            for k in ("max_bound", "n", "chunk_rows", "count", "bounds", "end_size")
            if k in args and isinstance(args[k], (int, str, list, dict))
        }
        if picked and len(bounds) < 5:
            bounds.append({"tool": call["tool"], **picked})
    stalled: bool | None = since >= stall_calls
    if undecodable and since >= stall_calls:
        stalled = None  # no transition evidence: unknown, never "stalled"

    challenge = Counter(
        a.get("problem") or a.get("challenge_id")
        for a in (c["_args"] for c in calls.values())
        if isinstance(a.get("problem") or a.get("challenge_id"), str)
    )
    result: dict[str, Any] = {
        "log": str(log),
        "attempt": index,
        "attempts": len(launches),
        "attempt_id": launch["attempt_id"],
        "session_mode": launch["session_mode"],
        "challenge_id": challenge.most_common(1)[0][0] if challenge else None,
        "thread_id": thread_id,
        "exit_code": exit_code,
        "killed": killed,
        "stats": {
            "calls_by_tool": by_tool,
            "error_classes": dict(errors),
            "calls": out_calls,
            "lean_tool_seconds": round(lean_ms / 1000.0, 3) if times else None,
            "tool_busy_seconds": busy,
            "wall_seconds": wall,
            "unobserved_seconds": round(wall - busy, 3)
            if complete and wall is not None and busy is not None
            else None,
            "timing_complete": complete,
            "timing_source": "runner-observed, sampled at <=100 ms" if times else None,
            "usage_events": usage_events,
            "stall": {
                "stalled": stalled,
                "calls_since_progress": since,
                "stall_calls": stall_calls,
                "last_progress_item": last_progress,
                "focus_goal_ids": [g for g, _ in focus.most_common(3)],
                "approach": [t for t, _ in approach.most_common(4)],
                "bounds": bounds,
            },
        },
        "tokens": tokens,
    }
    if keep_items:
        result["_calls"] = [calls[i] for i in order]
    return result


def main(argv: list[str]) -> None:
    parser = argparse.ArgumentParser(prog="lemmata-mcp telemetry", description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("--timings", type=Path)
    parser.add_argument("--attempt", type=int)
    parser.add_argument("--stall-calls", type=int, default=DEFAULT_STALL_CALLS)
    args = parser.parse_args(argv)
    try:
        result = parse_attempt(args.log, args.timings, args.attempt, args.stall_calls)
    except (OSError, ValueError) as e:
        sys.exit(f"lemmata-mcp telemetry: {e}")
    sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[union-attr]
    print(json.dumps(result, ensure_ascii=False))
