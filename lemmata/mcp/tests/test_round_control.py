"""F.6: stall detection, attributable dead ends and the soft round target."""

from __future__ import annotations

import json
import shutil
import subprocess
import time
import unittest
import uuid

import _support as S
from test_telemetry import completed, marker, started, usage

from lemmata_mcp import board


def make_tree(problem: str) -> tuple[int, int, int]:
    """Root split into two open children; returns (root, child_a, child_b)."""
    root = board.ensure_root(problem, "fixture root")
    db = board.connect()
    lemma = board.add_lemma(problem, f"split_{uuid.uuid4().hex[:6]}", "s", "s", [], board.GOAL_OWNER, db)  # fmt: skip
    split = db.execute(
        "INSERT INTO goal_splits (goal_id, relation, lemma_id, weaken_lemma_ids, created_at)"
        " VALUES (?, 'case', ?, '[null, null]', ?)",
        (root, lemma, time.time()),
    ).lastrowid
    a = board._insert_goal(db, problem, root, split, "∀ n : ℕ, n % 2 = 0 → P n", "even n")
    b = board._insert_goal(db, problem, root, split, "∀ n : ℕ, n % 2 = 1 → P n", "odd n")
    db.execute("UPDATE goals SET status = 'split' WHERE id = ?", (root,))
    return root, a, b


def fail_close(item: str, problem: str, goal: int) -> list[str]:
    args = {"problem": problem, "goal_id": goal, "proof": "by omega", "timeout_s": 300}
    data = {"closed": [], "reason": f"`goal_{goal}_closed` does not fully check",
            "check": {"ok": False, "errors": [{"text": "omega failed"}]}}  # fmt: skip
    return [started(item, "lean", "goal_close", args), completed(item, data, "lean", "goal_close")]


def inert(item: str) -> list[str]:
    return [started(item), completed(item, {"ok": False, "errors": [{"text": "type mismatch"}]})]


class RoundControl(unittest.TestCase):
    def write_log(self, lines: list[str], attempt: str) -> str:
        path = S.HOME / "scratch" / f"{attempt}.log"
        path.write_text("\n".join([marker(attempt), *lines, usage(output_tokens=1)]) + "\n")
        return str(path)

    def record(self, problem: str, log: str, attempt: str, round_: int = 1) -> dict:
        return S.cli_json(
            "goals", "record-attempt", problem, "--round", str(round_), "--log", log,
            "--attempt-id", attempt,
        )  # fmt: skip

    def test_stall_dead_ends_and_prompt(self) -> None:
        stalled = S.freeze_fixture(
            "stalled fixture", "∀ n : ℕ, P n", "def P (n : ℕ) : Prop := True"
        )
        healthy = S.freeze_fixture(
            "healthy fixture", "∀ m : ℕ, P m", "def P (n : ℕ) : Prop := True"
        )
        _, a, _ = make_tree(stalled)
        _, c, _ = make_tree(healthy)

        # Stalled: one attributable failure, 12 inert checks, a bounded search success.
        attempt = str(uuid.uuid4())
        enum_args = {"predicate": "...", "variables": [{"name": "n"}], "max_bound": 10**6}
        lines = [*fail_close("item_1", stalled, a)]
        for i in range(12):
            lines += inert(f"item_{i + 2}")
        lines += [
            started("item_20", "compute", "enumerate", enum_args),
            completed("item_20", {"outcome": "no_witness_in_domain", "evaluated": 10**6},
                      "compute", "enumerate"),
        ]  # fmt: skip
        log = self.write_log(lines, attempt)
        first = self.record(stalled, log, attempt)
        self.assertTrue(first["stalled"])
        self.assertEqual(first["calls_since_progress"], 14)
        self.assertEqual(len(first["inserted_ids"]), 1)
        self.assertEqual(len(first["coverage_ids"]), 1)
        self.assertTrue(any(s["reason"] == "not attributable to a goal" for s in first["skipped"]))

        again = self.record(stalled, log, attempt)  # resume: same attempt ingested again
        self.assertEqual(again["inserted_ids"], [])
        self.assertEqual(again["coverage_ids"], [])
        self.assertTrue(any(s["reason"] == "already recorded" for s in again["skipped"]))
        rows = (
            board.connect()
            .execute(
                "SELECT * FROM dead_ends WHERE problem = ? AND owner = ?",
                (stalled, board.ROUND_RUNNER),
            )
            .fetchall()
        )
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]["outcome"], "failed")
        self.assertEqual(json.loads(rows[0]["item_ids"]), ["item_1"])
        self.assertEqual(rows[0]["attempt_id"], attempt)

        # A manual dead end shows up in tried-so-far too.
        board.dead_end_add(stalled, "∀ n, Q n", ["simp"], "failed", {"s": 5}, owner="worker-1")

        # Healthy: the failure is followed by the goal's actual closure.
        attempt2 = str(uuid.uuid4())
        ok = {"closed": [c], "root_closed": False}
        args = {"problem": healthy, "goal_id": c, "proof": "by simp"}
        lines2 = [
            *fail_close("item_1", healthy, c),
            started("item_2", "lean", "goal_close", args),
            completed("item_2", ok, "lean", "goal_close"),
            *inert("item_3"),
        ]
        rec2 = self.record(healthy, self.write_log(lines2, attempt2), attempt2)
        self.assertFalse(rec2["stalled"])
        self.assertEqual(rec2["calls_since_progress"], 1)
        self.assertEqual(rec2["inserted_ids"], [])
        self.assertTrue(any(s["reason"] == "goal closed later" for s in rec2["skipped"]))

        # Ambiguous: a register_lemma failure naming no lemma of this problem.
        attempt3 = str(uuid.uuid4())
        lines3 = [
            started("item_1", "lean", "register_lemma", {"lemma_id": 999999, "code": "x"}),
            completed("item_1", {"registered": False, "reason": "does not fully check"},
                      "lean", "register_lemma"),
        ]  # fmt: skip
        rec3 = self.record(healthy, self.write_log(lines3, attempt3), attempt3)
        self.assertEqual(rec3["skipped"][0]["reason"], "ambiguous lemma linkage")

        prompt = S.cli("goals", "prompt", stalled, "--round", "2").stdout
        self.assertIn("uniform in the parameter", prompt)
        self.assertIn(f"goal {a}", prompt.split("Stall:")[1])
        self.assertIn(f"dead end {rows[0]['id']}", prompt)
        self.assertIn("bounded evidence only", prompt)
        self.assertIn("worker-1", prompt)
        self.assertNotIn("uniform in the parameter", S.cli("goals", "prompt", healthy, "--round", "2").stdout)  # fmt: skip
        # A user template without the new fields still renders.
        template = S.HOME / "scratch" / "t.txt"
        template.write_text("Round {round} of {problem}: {open_leaves}\n")
        self.assertTrue(S.cli("goals", "prompt", stalled, "--round", "2", "--template", str(template)).stdout.startswith("Round 2"))  # fmt: skip

    def test_runner_dry_run_states_target_and_cap(self) -> None:
        win = S.windows_temp()
        if win is None:
            self.skipTest("needs powershell.exe (WSL on Windows)")
        # The dry run reads the installed state (read-only goals prompt) for a real challenge.
        problem = "2b1a80c7fc262a96"
        out = subprocess.run(
            ["powershell.exe", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File",
             S.to_windows(S.REPO / "lemmata" / "rounds.ps1"), "-Challenge", problem,
             "-Name", "f6", "-MaxRounds", "2", "-DryRun", "-OutDir", S.to_windows(win)],
            capture_output=True, text=True, timeout=300, stdin=subprocess.DEVNULL,
        )  # fmt: skip
        try:
            self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
            prompt = (win / "f6-r1-prompt.txt").read_text(encoding="utf-8")
            self.assertIn("within 25 minutes (soft target)", prompt)
            self.assertIn("hard cap is 30 minutes", prompt)
            runner = (win / "f6-runner.log").read_text(encoding="utf-8")
            self.assertIn("round target 25m, round cap 0.5h, stall 12 calls", runner)
            launch = (win / "f6-r1-launch.cmd").read_text(encoding="utf-8")
            self.assertRegex(launch, r"ROUND_LAUNCH r1 ATTEMPT=[0-9a-f-]{36} MODE=fresh")
        finally:
            shutil.rmtree(win, ignore_errors=True)

    def test_old_run_jsonl_still_resumes(self) -> None:
        source = S.RUN / "a100800v2-run.jsonl"
        win = S.windows_temp()
        if win is None or not source.exists():
            self.skipTest("needs powershell.exe and the historical run files")
        # The historical run without its final record: a schema-1 run interrupted after r3.
        rounds = [x for x in source.read_text(encoding="utf-8").splitlines() if '"final"' not in x]
        (win / "old-run.jsonl").write_text("\n".join(rounds) + "\n", encoding="utf-8")
        out = subprocess.run(
            ["powershell.exe", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File",
             S.to_windows(S.REPO / "lemmata" / "rounds.ps1"), "-Challenge", "2b1a80c7fc262a96",
             "-Name", "old", "-Resume", "-MaxRounds", "5", "-DryRun", "-OutDir", S.to_windows(win)],
            capture_output=True, text=True, timeout=300, stdin=subprocess.DEVNULL,
        )  # fmt: skip
        try:
            self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
            runner = (win / "old-runner.log").read_text(encoding="utf-8")
            self.assertIn("resuming at round 4 from thread 01a22080-6dfa-7612-845e-ade2f020ca38", runner)  # fmt: skip
            launch = (win / "old-r4-launch.cmd").read_text(encoding="utf-8")
            self.assertIn("fork 01a22080-6dfa-7612-845e-ade2f020ca38", launch)
            self.assertIn("MODE=fork", launch)
        finally:
            shutil.rmtree(win, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
