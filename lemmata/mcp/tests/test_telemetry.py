"""F.2: per-attempt tool-call telemetry (parser, live runner timings, Learn round table)."""

from __future__ import annotations

import json
import subprocess
import unittest
import uuid
from pathlib import Path

import _support as S

from lemmata_mcp import telemetry

A1 = "11111111-1111-1111-1111-111111111111"
A2 = "22222222-2222-2222-2222-222222222222"


def started(item_id: str, server: str = "lean", tool: str = "check", args=None) -> str:
    item = {"id": item_id, "type": "mcp_tool_call", "server": server, "tool": tool,
            "arguments": args or {}, "result": None, "error": None, "status": "in_progress"}  # fmt: skip
    return json.dumps({"type": "item.started", "item": item}, separators=(",", ":"))


def completed(item_id: str, data, server="lean", tool="check", status="completed", error=None):
    result = {"content": [{"type": "text", "text": json.dumps(data)}], "structured_content": data}
    item = {"id": item_id, "type": "mcp_tool_call", "server": server, "tool": tool,
            "arguments": {}, "result": result, "error": error, "status": status}  # fmt: skip
    return json.dumps({"type": "item.completed", "item": item}, separators=(",", ":"))


def usage(**tokens) -> str:
    return json.dumps({"type": "turn.completed", "usage": tokens})


def marker(attempt: str | None = None) -> str:
    extra = f" ATTEMPT={attempt} MODE=fork" if attempt else ""
    return f"===== ROUND_LAUNCH r1{extra} START_LOCAL=2026-11-27 23:53:37.30 ====="


def timing(attempt: str, item: str, phase: str, ms: float) -> str:
    return json.dumps({"a": attempt, "id": item, "p": phase, "utc": f"t{ms}", "ms": ms})


class Parser(unittest.TestCase):
    def setUp(self) -> None:
        self.dir = S.HOME / "scratch" / uuid.uuid4().hex
        self.dir.mkdir()

    def write(self, name: str, lines: list[str]) -> Path:
        path = self.dir / name
        path.write_bytes(("\n".join(lines) + "\n").encode())
        return path

    def test_overlapping_calls_pair_by_id(self) -> None:
        log = self.write("a.log", [
            marker(A1), started("item_1"), started("item_2", "compute", "sage"),
            completed("item_2", {"stdout": "4"}, "compute", "sage"),
            completed("item_1", {"ok": False, "errors": [{"text": "unknown identifier"}]}),
            usage(input_tokens=100, cached_input_tokens=60, output_tokens=7),
            "ROUND_EXIT_CODE=0 END_LOCAL=2026-11-27 23:54:37.30",
        ])  # fmt: skip
        timings = self.write("a.jsonl", [
            timing(A1, "launch", "started", 0), timing(A1, "item_1", "started", 1000),
            timing(A1, "item_2", "started", 1500), timing(A1, "item_2", "completed", 2000),
            timing(A1, "item_1", "completed", 3000), timing(A1, "launch", "completed", 10000),
            "not json", timing(A2, "item_1", "started", 5),
        ])  # fmt: skip
        r = telemetry.parse_attempt(log, timings)
        calls = {c["id"]: c for c in r["stats"]["calls"]}
        self.assertEqual(calls["item_1"]["elapsed_ms"], 2000)
        self.assertEqual(calls["item_2"]["elapsed_ms"], 500)
        self.assertEqual(calls["item_1"]["error_class"], "lean_elaboration")
        self.assertEqual(r["stats"]["tool_busy_seconds"], 2.0)  # union, not the 2.5 s sum
        self.assertEqual(r["stats"]["lean_tool_seconds"], 2.0)
        self.assertEqual(r["stats"]["wall_seconds"], 10.0)
        self.assertEqual(r["stats"]["unobserved_seconds"], 8.0)
        self.assertTrue(r["stats"]["timing_complete"])
        self.assertEqual(r["stats"]["calls_by_tool"]["lean.check"], {"started": 1, "completed": 1, "errors": 1})  # fmt: skip
        self.assertEqual(r["tokens"]["output_tokens"], 7)
        self.assertIsNone(r["tokens"]["reasoning_output_tokens"])
        self.assertEqual(r["attempt_id"], A1)
        self.assertEqual(r["session_mode"], "fork")

    def test_duplicate_ids_across_retries(self) -> None:
        log = self.write("b.log", [
            marker(A1), started("item_1"), completed("item_1", {"ok": True}),
            completed("item_1", {"ok": False, "errors": ["dup"]}),  # duplicate completion
            usage(output_tokens=5), "ROUND_EXIT_CODE=1 END_LOCAL=x",
            marker(A2), started("item_1", "verdict", "get_challenge"),
            completed("item_1", {"title": "t"}, "verdict", "get_challenge"),
            usage(output_tokens=11), usage(output_tokens=2),
        ])  # fmt: skip
        timings = self.write("b.jsonl", [
            timing(A1, "item_1", "started", 0), timing(A1, "item_1", "completed", 900),
            timing(A2, "item_1", "started", 0), timing(A2, "item_1", "completed", 40),
        ])  # fmt: skip
        last = telemetry.parse_attempt(log, timings)
        self.assertEqual((last["attempt"], last["attempts"]), (2, 2))
        self.assertEqual(last["stats"]["calls"][0]["tool"], "get_challenge")
        self.assertEqual(last["stats"]["calls"][0]["elapsed_ms"], 40)
        self.assertEqual(last["tokens"]["output_tokens"], 13)  # two usage events summed
        first = telemetry.parse_attempt(log, timings, attempt=1)
        self.assertEqual(first["stats"]["calls"][0]["status"], "ok")  # first completion wins
        self.assertEqual(first["stats"]["calls"][0]["elapsed_ms"], 900)
        self.assertEqual(telemetry.parse_attempt(log, attempt_id=A1)["attempt"], 1)

    def test_partial_and_malformed_lines(self) -> None:
        log = self.dir / "c.log"
        good = (marker(A1) + "\n" + started("item_1") + "\n").encode()
        torn = completed("item_1", {"ok": True, "note": "ℕ∀"}).encode()[:-9]  # cut mid-UTF-8
        log.write_bytes(good + torn)
        r = telemetry.parse_attempt(log)
        self.assertEqual(r["stats"]["calls"][0]["status"], "unfinished")

    def test_legacy_missing_usage(self) -> None:
        log = self.write("d.log", [started("item_1"), completed("item_1", {"ok": True})])
        r = telemetry.parse_attempt(log)
        self.assertEqual(r["tokens"], dict.fromkeys(telemetry.TOKEN_KEYS))
        self.assertIsNone(r["attempt_id"])
        self.assertIsNone(r["stats"]["calls"][0]["elapsed_ms"])
        self.assertIsNone(r["stats"]["wall_seconds"])
        log2 = self.write("d2.log", [marker(), usage(output_tokens=3)])
        self.assertIsNone(telemetry.parse_attempt(log2)["tokens"]["input_tokens"])

    def test_killed_and_unknown_times(self) -> None:
        log = self.write("e.log", [
            marker(A1), started("item_1", "lean", "goal_close"), started("item_2"),
            completed("item_2", None, status="failed", error={"message": "connection closed"}),
            json.dumps({"type": "item.completed", "item": {"id": "item_9", "type": "error",
                                                           "message": "noise"}}),
            "ROUND_KILLED 2026-11-28T00:00:00",
        ])  # fmt: skip
        timings = self.write("e.jsonl", [timing(A1, "item_1", "started", 10)])
        r = telemetry.parse_attempt(log, timings)
        calls = {c["id"]: c for c in r["stats"]["calls"]}
        self.assertEqual(set(calls), {"item_1", "item_2"})  # error items are not tool calls
        self.assertEqual(calls["item_1"]["status"], "unfinished")
        self.assertIsNone(calls["item_1"]["end_utc"])
        self.assertEqual(calls["item_2"]["error_class"], "transport")
        self.assertTrue(r["killed"])
        self.assertFalse(r["stats"]["timing_complete"])
        self.assertIsNone(r["stats"]["unobserved_seconds"])

    def test_historical_r3_log(self) -> None:
        log = S.RUN / "a100800v2-r3.log"
        if not log.exists():
            self.skipTest(f"{log} not available")
        r = S.cli_json("telemetry", str(log))
        self.assertEqual(sum(v["completed"] for v in r["stats"]["calls_by_tool"].values()), 89)
        self.assertEqual(len(r["stats"]["calls"]), 89)
        self.assertEqual(r["tokens"]["output_tokens"], 195759)
        self.assertEqual(r["tokens"]["reasoning_output_tokens"], 108874)
        self.assertTrue(all(c["elapsed_ms"] is None for c in r["stats"]["calls"]))
        self.assertIsNone(r["stats"]["lean_tool_seconds"])
        self.assertEqual(r["challenge_id"], "2b1a80c7fc262a96")


EMITTER = r"""
param([string]$Log)
$fs = [IO.File]::Open($Log, 'Append', 'Write', 'ReadWrite')
function Put([byte[]]$b) { $fs.Write($b, 0, $b.Length); $fs.Flush() }
$u = New-Object Text.UTF8Encoding($false)
Put $u.GetBytes('{"type":"thread.started","thread_id":"01a22080-6dfa-7612-845e-ade2f020ca38"}' + "`n")
Put $u.GetBytes('{"type":"item.started","item":{"id":"item_1","type":"mcp_tool_call","server":"lean","tool":"check","arguments":{"code":"theorem ℕ"},"result":null,"error":null,"status":"in_progress"}}' + "`n")
Start-Sleep -Milliseconds 1500
$line = $u.GetBytes('{"type":"item.completed","item":{"id":"item_1","type":"mcp_tool_call","server":"lean","tool":"check","arguments":{},"result":{"content":[],"structured_content":{"ok":true,"note":"∀ℕ"}},"error":null,"status":"completed"}}' + "`n")
$cut = $line.Length - 30  # inside the multi-byte note
Put $line[0..($cut - 1)]
Start-Sleep -Milliseconds 400
Put $line[$cut..($line.Length - 1)]
Put $u.GetBytes('{"type":"turn.completed","usage":{"input_tokens":10,"cached_input_tokens":4,"output_tokens":3,"reasoning_output_tokens":1}}' + "`n")
$fs.Dispose()
"""

DRIVER = r"""
param([string]$Launch, [string]$Log, [string]$Timings, [string]$Attempt)
. '{launch_ps1}'
$r = Invoke-Launch $Launch $Log 60000 $Timings $Attempt
[Console]::Out.WriteLine((ConvertTo-Json $r -Compress))
"""


class LiveLaunch(unittest.TestCase):
    def test_invoke_launch_times_calls_and_learn_shows_them(self) -> None:
        win = S.windows_temp()
        if win is None:
            self.skipTest("needs powershell.exe (WSL on Windows)")
        attempt = str(uuid.uuid4())
        (win / "emit.ps1").write_text(EMITTER, encoding="utf-8-sig")
        log, timings = win / "t-r1.log", win / "t-r1-timings.jsonl"
        w = {p: S.to_windows(win / p) for p in ("emit.ps1", "t-r1.log", "t-r1-timings.jsonl")}
        launch = win / "t-r1-launch.cmd"
        launch.write_text(
            "@echo off\r\n"
            f'echo ===== ROUND_LAUNCH r1 ATTEMPT={attempt} MODE=fresh START_LOCAL=%DATE% %TIME% =====>> "{w["t-r1.log"]}"\r\n'
            f'powershell -NoProfile -ExecutionPolicy Bypass -File "{w["emit.ps1"]}" -Log "{w["t-r1.log"]}"\r\n'
            f'echo ROUND_EXIT_CODE=0 END_LOCAL=%DATE% %TIME%>> "{w["t-r1.log"]}"\r\n'
            "exit 0\r\n",
            encoding="ascii",
        )
        log.write_bytes(b"older launch line\n")  # reading starts at the attempt's initial EOF
        driver = win / "driver.ps1"
        launch_ps1 = S.to_windows(S.REPO / "lemmata" / "launch.ps1")
        driver.write_text(DRIVER.replace("{launch_ps1}", launch_ps1), encoding="utf-8-sig")
        out = subprocess.run(
            ["powershell.exe", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File",
             S.to_windows(driver), S.to_windows(launch), w["t-r1.log"],
             w["t-r1-timings.jsonl"], attempt],
            capture_output=True, text=True, timeout=120, stdin=subprocess.DEVNULL,
        )  # fmt: skip
        self.assertEqual(out.returncode, 0, out.stderr)
        result = json.loads(out.stdout.strip().splitlines()[-1])
        self.assertEqual(result["exit"], 0)
        self.assertFalse(result["killed"])
        records = [json.loads(x) for x in timings.read_text().splitlines()]
        item = [r for r in records if r["id"] == "item_1"]
        self.assertEqual([r["p"] for r in item], ["started", "completed"])  # once each
        r = S.cli_json("telemetry", str(log), "--timings", str(timings))
        call = r["stats"]["calls"][0]
        # 1.5 s + 0.4 s split write; 100 ms sampling plus process start jitter.
        self.assertGreater(call["elapsed_ms"], 1700)
        self.assertLess(call["elapsed_ms"], 2600)
        self.assertTrue(r["stats"]["timing_complete"])
        self.assertEqual(r["tokens"]["output_tokens"], 3)

        cid = S.freeze_fixture("telemetry fixture", "True")
        record = {
            "schema_version": 2, "round": 1, "challenge_id": cid, "attempt_id": attempt,
            "attempt": r["attempt"], "session_mode": "fresh", "stats": r["stats"],
            "tokens": r["tokens"], "snapshot": {"progress": True},
        }  # fmt: skip
        legacy = {"round": 1, "thread_id": None, "snapshot": None}  # a schema-1 record
        other = {**record, "challenge_id": "ffffffffffffffff", "round": 9}
        jsonl = win / "t-run.jsonl"
        jsonl.write_text(
            "\n".join(json.dumps(x) for x in (legacy, record, other, {"final": "verdict"})) + "\n"
        )
        page = S.HOME / "scratch" / "learn.html"
        S.cli("learn", cid, "--out", str(page), "--run-jsonl", str(jsonl))
        html = page.read_text(encoding="utf-8")
        self.assertIn('id="h-rounds"', html)
        rows = html.split('<table class="rounds">')[1].split("</tbody>")[0].count("<tr>") - 1
        self.assertEqual(rows, 2)  # legacy + this attempt; other challenge and final skipped
        self.assertIn("portfolio 0 · repair 0 · step 0 · batch_check 0 · lean_lsp 0", html)
        self.assertIn('<span class="na">unavailable</span>', html)  # legacy fields
        self.assertNotIn(">9<", html)


if __name__ == "__main__":
    unittest.main()
