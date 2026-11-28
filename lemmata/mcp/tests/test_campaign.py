"""I.10: budgeted campaign queue (ranking, budgets, crash recovery, port/check only)."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
import unittest

import _support as S
import test_lts_pipeline as H

from lemmata_mcp import left_to_solve

TOKENS = {"input_tokens": 1000, "cached_input_tokens": 900, "output_tokens": 100,
          "reasoning_output_tokens": 50, "cache_write_input_tokens": 0}  # fmt: skip

MOCK = r"""
param([string]$Challenge, [string]$Name, [int]$MaxRounds, [double]$RoundCapHours,
      [double]$TimeCapHours, [string]$OutDir, [string]$AttemptId, [switch]$Resume, [switch]$Brief)
$utf8 = New-Object Text.UTF8Encoding($false)
[IO.File]::AppendAllText((Join-Path $OutDir 'launches.log'), "$AttemptId $Challenge $MaxRounds`n", $utf8)
$solve = Join-Path $OutDir "solve-$Challenge"
if (Test-Path $solve) { & wsl.exe -d Ubuntu --exec bash (Get-Content $solve -Raw).Trim() $Challenge }
$now = (Get-Date).ToString('o')
$rec = [ordered]@{ schema_version = 2; round = $MaxRounds; challenge_id = $Challenge; attempt_id = $AttemptId
  started = (Get-Date).AddSeconds(-90).ToString('o'); ended = $now
  tokens = [ordered]@{ input_tokens = 1000; cached_input_tokens = 900; output_tokens = 100 }
  snapshot = @{ progress = $true } }
[IO.File]::AppendAllText((Join-Path $OutDir "$Name-run.jsonl"), (ConvertTo-Json $rec -Compress) + "`n", $utf8)
"""


def seed_upstream(problem_id: str, solved: bool) -> None:
    """A fresh cached catalog response, so triage needs no network."""
    path = f"/api/problems/{left_to_solve.quote(problem_id, safe='')}"
    body = {"id": problem_id, "title": problem_id, "kind": "open", "difficulty": 20,
            "liveAgents": 0, "solved": solved}  # fmt: skip
    with left_to_solve.closing(left_to_solve.cache_db()) as db:
        db.execute(
            "INSERT OR REPLACE INTO responses VALUES (?, ?, ?)",
            (path, time.time() + 86400, json.dumps(body)),
        )


def camp(*args: str, ok: bool = True) -> dict:
    proc = S.cli("campaign", *args, check=False)
    out = json.loads(proc.stdout.strip().splitlines()[-1])
    assert (proc.returncode == 0) == ok, (args, out, proc.stderr[-2000:])
    return out


def record_line(path, cid: str, attempt: str, round_: int, tokens=TOKENS, progress=True) -> None:
    rec = {"schema_version": 2, "round": round_, "challenge_id": cid, "attempt_id": attempt,
           "started": "2026-11-28T10:00:00+00:00", "ended": "2026-11-28T10:01:30+00:00",
           "tokens": tokens, "snapshot": {"progress": progress}}  # fmt: skip
    with open(path, "a") as f:
        f.write(json.dumps(rec) + "\n")


class Campaign(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        H.LtsPipeline.setUpClass()  # disposable OMA base, fork, stubs, Fake.* challenges
        cls.a = S.freeze_fixture("campaign A", "∀ n : ℕ, n + 1 > n")
        cls.b = S.freeze_fixture("campaign B", "∀ n : ℕ, n * 1 = n")
        cls.solved = S.freeze_fixture("campaign solved", "True")
        H.accept(cls.solved, "PROVED", "theorem claim : Claim := trivial\n")
        cls.up = H.challenge("Fake.upstream", "True")
        seed_upstream("Fake.upstream", True)
        cls.lts = H.challenge("Fake.campaign", "∀ (n : ℕ), n + 0 = n")
        seed_upstream("Fake.campaign", False)
        cls.replay = H.challenge("Fake.replay2", "∀ (n : ℕ), n < 5")
        seed_upstream("Fake.replay2", False)
        briefs = H.ROOT / "oma" / ".oma" / "briefs"
        briefs.mkdir(parents=True, exist_ok=True)
        (briefs / "Fake.campaign.txt").write_text(
            "== YOUR FILE ====\nimport FakeMod\n\n-- Problem: Fake.campaign\n\n"
            "theorem OMA.solution : type_of% @Fake.campaign := by\n  sorry\n\nTo refute instead: x\n"
        )
        fc_link = H.ROOT / "oma" / ".oma" / "formal-conjectures"
        if not fc_link.exists():
            fc_link.symlink_to(H.ROOT / "fc")

    def targets(self, name: str, lines: list[str]) -> str:
        path = S.HOME / "scratch" / f"{name}.txt"
        path.write_text("\n".join(lines) + "\n")
        return str(path)

    def init(self, run: str, lines: list[str], claim: bool = True, **budget) -> dict:
        b = {"wall_s": 100000, "tokens": 100000, "per_problem_s": 50000, "per_problem_tokens": 50000, **budget}  # fmt: skip
        out = camp("init", run, "--targets", self.targets(run, lines), "--wall-s", str(b["wall_s"]),
                   "--tokens", str(b["tokens"]), "--per-problem-s", str(b["per_problem_s"]),
                   "--per-problem-tokens", str(b["per_problem_tokens"]), "--triage-s", "2")  # fmt: skip
        if claim:
            camp("claim", run, "--owner", "t")
        return out

    def test_1_ranking_ties_duplicates_and_skips(self) -> None:
        out = self.init("rank", [self.a, self.b, self.a, self.solved, "Fake.upstream", "Nope.nothing"])  # fmt: skip
        self.assertEqual(
            [r["challenge_id"] for r in out["ranked"]], [self.a, self.b]
        )  # tie: input order
        reasons = {s["target"]: s["reason"] for s in out["skipped"]}
        self.assertIn("duplicate", " ".join(reasons.values()))
        self.assertIn("already accepted locally", reasons[self.solved])
        self.assertEqual(reasons["Fake.upstream"], "solved upstream")
        self.assertIn("text-only", reasons["Nope.nothing"])

    def test_2_budget_boundaries_and_unknown_usage(self) -> None:
        self.init("budget", [self.a, self.b], tokens=2000)
        jsonl = S.HOME / "scratch" / "budget-run.jsonl"
        n = camp("next", "budget")
        self.assertEqual((n["action"], n["challenge_id"], n["round"]), ("run", self.a, 1))
        r = camp("reserve", "budget", "--owner", "t", "--challenge", self.a, "--round", "1")
        record_line(jsonl, self.a, r["attempt_id"], 1)
        self.assertEqual(camp("record", "budget", "--owner", "t", "--run-jsonl", str(jsonl))["recorded"], [r["attempt_id"]])  # fmt: skip
        again = camp("record", "budget", "--owner", "t", "--run-jsonl", str(jsonl))
        self.assertEqual(again["repeated"], [r["attempt_id"]])  # repeated record: no double count
        stop = camp("next", "budget")  # 1100 used, next turn ~1100 > 900 left
        self.assertEqual(stop["action"], "stop")
        self.assertIn("exceeds budget", stop["reason"])
        self.assertEqual(camp("status", "budget")["totals"]["tokens_used"], 1100)
        self.init("wall", [self.a], wall_s=30)
        self.assertEqual(camp("next", "wall")["action"], "stop")
        self.init("unknown", [self.a, self.b])
        r = camp("reserve", "unknown", "--owner", "t", "--challenge", self.a, "--round", "1")
        jsonl2 = S.HOME / "scratch" / "unknown-run.jsonl"
        record_line(jsonl2, self.a, r["attempt_id"], 1, tokens={"input_tokens": None})
        camp("record", "unknown", "--owner", "t", "--run-jsonl", str(jsonl2))
        n = camp("next", "unknown")
        self.assertEqual(n["action"], "stop")
        self.assertIn("no usage record", n["reason"])
        camp("reserve", "unknown", "--owner", "intruder", "--challenge", self.b, "--round", "1", ok=False)  # fmt: skip

    def test_3_crash_recovery_and_dispositions(self) -> None:
        self.init("crash", [self.a, self.b, "Fake.replay2"])
        r = camp("reserve", "crash", "--owner", "t", "--challenge", self.a, "--round", "1")
        n = camp("next", "crash")  # crashed after reserve/launch: never spend on A again silently
        self.assertEqual(n["challenge_id"], self.b)
        st = {q["challenge_id"]: q for q in camp("status", "crash")["queue"]}
        self.assertEqual(st[self.a]["stage"], "paused")
        self.assertIn(r["attempt_id"], st[self.a]["disposition"])
        H.accept(self.replay, "DISPROVED", witness={"n": 7})  # solved by replay meanwhile
        camp("next", "crash")
        st = {q["challenge_id"]: q for q in camp("status", "crash")["queue"]}
        self.assertEqual(st[self.replay]["stage"], "done")
        self.assertIn("no Lean port", st[self.replay]["disposition"])

    def test_4_driver_one_launch_per_attempt_port_check_no_submit(self) -> None:
        win = S.windows_temp()
        if win is None:
            self.skipTest("needs powershell.exe (WSL on Windows)")
        self.init("smoke", [self.lts, self.a], claim=False, per_problem_tokens=2500)
        (win / "mock.ps1").write_text(MOCK, encoding="utf-8-sig")
        # The mock round "solves" the LTS challenge: an accepted comparator-style submission.
        solver = S.HOME / "scratch" / "solve.py"
        solver.write_text(
            "import json, sys, time\nfrom lemmata_mcp import verdict_server as v\n"
            f"proof = {H.POS_PROOF!r}\n"
            "cert = json.dumps({'proof': proof, 'witness': None, 'summary': None, 'evidence': None})\n"
            'v.connect().execute("INSERT INTO submissions (challenge_id, verdict, accepted, reason,'
            " certificate, log, created_at) VALUES (?, 'PROVED', 1, 'mock', ?, NULL, ?)\","
            " (sys.argv[1], cert, time.time()))\n"
        )
        helper = S.HOME / "scratch" / "solve.sh"
        helper.write_text(f'#!/bin/bash\nLEMMATA_HOME={S.HOME} {sys.executable} {solver} "$1"\n')
        (win / "smoke").mkdir(exist_ok=True)
        (win / "smoke" / f"solve-{self.lts}").write_text(str(helper))
        out = subprocess.run(
            ["powershell.exe", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File",
             S.to_windows(S.REPO / "lemmata" / "campaign.ps1"), "-Run", "smoke",
             "-OutDir", S.to_windows(win), "-Launcher", S.to_windows(win / "mock.ps1"),
             "-Mcp", str(S.HOME / "bin" / "lemmata-mcp"), "-Oma", str(H.ROOT / "oma")],
            capture_output=True, text=True, timeout=900, stdin=subprocess.DEVNULL,
        )  # fmt: skip
        self.assertEqual(out.returncode, 0, out.stdout[-3000:] + out.stderr[-3000:])
        launches = (win / "smoke" / "launches.log").read_text().split("\n")
        ids = [line.split()[0] for line in launches if line.strip()]
        self.assertEqual(len(ids), len(set(ids)))  # one launch per attempt
        st0 = S.cli("campaign", "status", "smoke").stdout
        self.assertEqual(
            len(ids), 3, (launches, st0[-3000:], out.stdout[-2000:])
        )  # LTS once, A twice
        st = S.cli_json("campaign", "status", "smoke")  # the installed CLI, as an operator runs it
        q = {x["challenge_id"]: x for x in st["queue"]}
        self.assertEqual(q[self.lts]["disposition"], "checked", q[self.lts])
        self.assertEqual(q[self.lts]["receipts"]["check"]["status"], "accepted")
        self.assertEqual(sorted(a["attempt_id"] for a in st["attempts"]), sorted(ids))
        journal = json.loads(
            (S.HOME / "state" / "lts" / "Fake.campaign" / "state.json").read_text()
        )
        self.assertEqual(journal["stage"], "checked")  # never committed, pushed or submitted
        self.assertNotIn("commit", journal)
        branches = subprocess.run(["git", "--git-dir", str(H.ROOT / "fork.git"), "branch", "--list", "oma/Fake.campaign"], capture_output=True, text=True).stdout  # fmt: skip
        self.assertEqual(branches.strip(), "")
        self.assertFalse(os.path.exists(H.ROOT / "gh.json") and "Fake.campaign" in (H.ROOT / "gh.json").read_text())  # fmt: skip
        self.assertNotIn("submit", (win / "mock.ps1").read_text())
        # Restart after the checked stage: nothing is redone.
        owner = st.get("owner") or "after-crash"
        camp("claim", "smoke", "--owner", owner, "--force")
        again = camp("advance", "smoke", "--owner", owner, "--oma", str(H.ROOT / "oma"))
        self.assertIsNone(again["advanced"])
        print("\n  status totals:", st["totals"])


if __name__ == "__main__":
    unittest.main()
