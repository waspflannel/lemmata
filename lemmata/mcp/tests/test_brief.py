"""F.8: bounded brief handoff, compact board/challenge re-reads, -Fresh -Brief runner mode."""

from __future__ import annotations

import shutil
import subprocess
import unittest

import _support as S

from lemmata_mcp import board


class Brief(unittest.TestCase):
    def test_oversized_unicode_board_stays_bounded(self) -> None:
        cid = S.freeze_fixture("∀ unicode fixture", "∀ n : ℕ, " + "ℵ₀ ∧ " * 900 + "True")
        root = board.ensure_root(cid, "root ∀")
        db = board.connect()
        lemma = board.add_lemma(cid, "split_big", "s", "s", [], board.GOAL_OWNER, db)
        split = db.execute(
            "INSERT INTO goal_splits (goal_id, relation, lemma_id, weaken_lemma_ids, created_at)"
            " VALUES (?, 'case', ?, '[]', 0)",
            (root, lemma),
        ).lastrowid
        leaves = [
            board._insert_goal(db, cid, root, split, f"∀ k : ℕ, k = {i} → " + "∑ ∫ ≤ " * 80, "λ" * 400)
            for i in range(300)
        ]  # fmt: skip
        db.execute("UPDATE goals SET status = 'split' WHERE id = ?", (root,))
        for i in range(120):
            lid = board.add_lemma(cid, f"lem_ℕ_{i}", "∀ " * 200, None, [], "w", db)
            board.update_lemma(lid, db, status="proved", lean_source="theorem x : True := trivial")
        for i in range(30):
            board.dead_end_add(cid, f"∀ goal {i} " + "∃" * 500, ["simp", "omega"], "failed", {})
        text = S.cli("goals", "prompt", cid, "--round", "3", "--brief").stdout
        self.assertLessEqual(len(text.encode("utf-8")), 8 * 1024)
        self.assertIn(f"{leaves[0]} <- {root}", text)
        self.assertIn("more)", text)  # omitted counts
        self.assertIn("Retrieve detail by id", text)
        self.assertIn("Tried so far:", text)
        self.assertEqual(text.count("- dead end"), 5)

    def test_historical_rows_and_compact_reads(self) -> None:
        S.copy_real_state()
        for problem in ("2b1a80c7fc262a96", "5f8c55c0733a5f9e"):  # A100800, Agoh-Giuga
            text = S.cli("goals", "prompt", problem, "--round", "2", "--brief").stdout
            size = len(text.encode("utf-8"))
            self.assertLessEqual(size, 8 * 1024, problem)
            self.assertIn(f"challenge {problem}", text)
            print(f"\n  brief {problem}: {size} bytes")
        full, compact = S.call_tools(
            "whiteboard",
            [
                ("read", {"problem": "5f8c55c0733a5f9e"}),
                ("read", {"problem": "5f8c55c0733a5f9e", "compact": True}),
            ],
        )
        target = compact["lemmas"][0]["id"]
        one = S.call_tool("whiteboard", "read", {"problem": "5f8c55c0733a5f9e", "lemma_id": target})
        self.assertTrue(compact["compact"])
        self.assertEqual(compact["counts"]["lemmas"], len(full["lemmas"]))
        self.assertLess(len(str(compact)), len(str(full)) / 3)
        self.assertEqual(compact["dead_end_ids"][:3], sorted((d["id"] for d in full["dead_ends"]), reverse=True)[:3])  # fmt: skip
        # targeted full retrieval by id: the untruncated statement
        whole = next(x for x in full["lemmas"] if x["id"] == target)
        self.assertEqual(one["lemmas"], [whole])

    def test_challenge_hash_and_targeted_retrieval(self) -> None:
        cid = S.freeze_fixture("hash fixture", "∀ n : ℕ, n + 0 = n")
        full, missing, wrong = S.call_tools(
            "verdict",
            [
                ("get_challenge", {"challenge_id": cid}),
                ("get_challenge", {"challenge_id": cid, "compact": True}),
                ("get_challenge", {"challenge_id": cid, "compact": True, "known_hash": "0" * 64}),
            ],
        )
        self.assertIn("lean_prefix", full)
        digest = full["content_sha256"]
        same = S.call_tool(
            "verdict", "get_challenge", {"challenge_id": cid, "compact": True, "known_hash": digest}
        )
        self.assertTrue(same["unchanged"])
        self.assertNotIn("claim", same)
        self.assertNotIn("lean_prefix", same)
        for reply in (missing, wrong):
            self.assertFalse(reply["unchanged"])
            self.assertEqual(reply["claim"], "∀ n : ℕ, n + 0 = n")
            self.assertTrue(reply["full_payload_omitted"])
            self.assertNotIn("lean_prefix", reply)
            self.assertEqual(reply["content_sha256"], digest)

    def test_runner_fresh_brief_dry_run(self) -> None:
        win = S.windows_temp()
        if win is None:
            self.skipTest("needs powershell.exe (WSL on Windows)")
        out = subprocess.run(
            ["powershell.exe", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File",
             S.to_windows(S.REPO / "lemmata" / "rounds.ps1"), "-Challenge", "2b1a80c7fc262a96",
             "-Name", "f8", "-MaxRounds", "2", "-Fresh", "-Brief", "-DryRun",
             "-OutDir", S.to_windows(win)],
            capture_output=True, text=True, timeout=300, stdin=subprocess.DEVNULL,
        )  # fmt: skip
        try:
            self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
            prompt = (win / "f8-r1-prompt.txt").read_text(encoding="utf-8")
            self.assertIn("(brief handoff)", prompt)
            self.assertLessEqual(len(prompt.encode("utf-8")), 8 * 1024 + 400)  # + time target
            self.assertIn("MODE=fresh", (win / "f8-r1-launch.cmd").read_text(encoding="utf-8"))
            self.assertIn("fresh mode, brief", (win / "f8-runner.log").read_text(encoding="utf-8"))
        finally:
            shutil.rmtree(win, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
