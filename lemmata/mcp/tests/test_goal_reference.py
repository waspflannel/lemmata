"""G.1: submit a goal-tree verdict by reference (server-side reassembly, digest, comparator)."""

from __future__ import annotations

import json
import unittest
from pathlib import Path

import _support as S

from lemmata_mcp import board, goal_proof, verdict_server
from lemmata_mcp import lean_server as L

POS = "∀ n : ℕ, n + 0 = n"
NEG = "∃ n : ℕ, n + 1 = 0"


def submissions(cid: str) -> list[dict]:
    rows = verdict_server.connect().execute(
        "SELECT * FROM submissions WHERE challenge_id = ? ORDER BY id", (cid,)
    )
    return [dict(r) for r in rows]


class GoalReference(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.pos = S.freeze_checked("ref positive", POS)
        cls.neg = S.freeze_checked("ref negative", NEG)
        cls.open_ = S.freeze_checked("ref open", "∀ n : ℕ, n * 1 = n")
        cls.equiv = S.freeze_checked("ref equivalence", "∀ n : ℕ, 0 + n = n", require_equivalence=True)  # fmt: skip
        cls.witness = S.freeze_checked(
            "ref witness",
            "∀ n : ℕ, n < 5",
            predicate="def hypotheses(n):\n    return []\ndef conclusion(n):\n    return n < 5\n",
            variables=[{"name": "n", "type": "nat"}],
        )
        # Positive: a helper lemma (registered by name), used by a split, both cases closed.
        helper = L.register_lemma(
            code="theorem add_zero_helper (n : ℕ) : n + 0 = n := Nat.add_zero n",
            problem=cls.pos, name="add_zero_helper", informal="n + 0 = n",
        )  # fmt: skip
        assert helper["registered"], helper
        cls.helper = helper["lemma_id"]
        root = board.ensure_root(cls.pos, "root")
        split = L.goal_split(
            cls.pos, root,
            [{"lean_statement": "∀ n : ℕ, n % 2 = 0 → n + 0 = n"},
             {"lean_statement": "∀ n : ℕ, n % 2 = 1 → n + 0 = n"}],
            "by\n  intro h0 h1\n  unfold Claim\n  intro n\n"
            "  rcases Nat.mod_two_eq_zero_or_one n with h | h\n"
            "  · exact h0 n h\n  · exact h1 n h",
            ["by\n  intro h\n  unfold Claim at h\n  intro n _\n  exact h n"] * 2,
        )  # fmt: skip
        assert split["split"], split  # toy cases: the probe may flag them; still closes
        for child in split["children"]:
            done = L.goal_close(cls.pos, child, "fun n _ => add_zero_helper n", [cls.helper])
            assert done["closed"], done
        assert board.root_goal(cls.pos)["status"] == "closed"
        root_n = board.ensure_root(cls.neg, "root")
        refuted = L.goal_refute(cls.neg, root_n, "by unfold Claim; rintro ⟨n, h⟩; omega")
        assert refuted["root_refuted"], refuted
        root_e = board.ensure_root(cls.equiv, "root")
        assert L.goal_close(cls.equiv, root_e, "by unfold Claim; intro n; simp")["closed"]
        board.ensure_root(cls.open_, "root")
        S.stop_repl()

    def cert(self, cid: str, include: bool = False) -> dict:
        return S.call_tool("lean", "goal_certificate", {"problem": cid, "include_proof": include})

    def submit(self, cid: str, verdict: str, **kw) -> dict:
        return S.call_tool("verdict", "submit_verdict", {"challenge_id": cid, "verdict": verdict, **kw})  # fmt: skip

    def test_1_positive_by_reference_matches_inline(self) -> None:
        compact, full = S.call_tools(
            "lean",
            [("goal_certificate", {"problem": self.pos}),
             ("goal_certificate", {"problem": self.pos, "include_proof": True})],
        )  # fmt: skip
        self.assertNotIn("proof", compact)
        self.assertEqual(compact["verdict"], "PROVED")
        self.assertEqual(compact["bytes"], len(full["proof"].encode()))
        self.assertEqual(compact["sha256"], goal_proof.certificate_sha256(self.pos, "PROVED", full["proof"]))  # fmt: skip
        self.assertIn(self.helper, board.lemma_chain([board.root_goal(self.pos)["lemma_id"]]))
        ref = self.submit(self.pos, "PROVED", use_goal_certificate=True, expected_sha256=compact["sha256"])  # fmt: skip
        self.assertTrue(ref["accepted"], ref)
        self.assertEqual(ref["certificate_sha256"], compact["sha256"])
        self.assertTrue(Path(ref["details"]["log"]).exists())  # a real comparator log
        self.assertNotIn("theorem claim", json.dumps(ref))  # no proof bytes in the reply
        stored = json.loads(submissions(self.pos)[-1]["certificate"])
        self.assertEqual(stored["proof"], full["proof"])  # byte for byte
        self.assertEqual(stored["goal_certificate"]["sha256"], compact["sha256"])
        inline = self.submit(self.pos, "PROVED", proof=full["proof"])
        self.assertTrue(inline["accepted"], inline)
        self.assertNotIn("certificate_sha256", inline)

    def test_2_negative_by_reference(self) -> None:
        c = self.cert(self.neg)
        self.assertEqual(c["verdict"], "DISPROVED")
        wrong = self.submit(self.neg, "PROVED", use_goal_certificate=True)
        self.assertFalse(wrong["accepted"])
        self.assertIn("certifies DISPROVED", wrong["reason"])
        ok = self.submit(self.neg, "DISPROVED", use_goal_certificate=True, expected_sha256=c["sha256"])  # fmt: skip
        self.assertTrue(ok["accepted"], ok)
        self.assertTrue(Path(ok["details"]["log"]).exists())

    def test_3_open_stale_wrong_problem_and_misuse(self) -> None:
        opened = self.submit(self.open_, "PROVED", use_goal_certificate=True)
        self.assertIn("root goal is open", opened["reason"])
        pos_hash = self.cert(self.pos)["sha256"]
        for cid in (self.neg, self.open_):  # a digest from another challenge
            r = self.submit(cid, "DISPROVED" if cid == self.neg else "PROVED", use_goal_certificate=True, expected_sha256=pos_hash)  # fmt: skip
            self.assertFalse(r["accepted"])
        stale = self.submit(self.pos, "PROVED", use_goal_certificate=True, expected_sha256="0" * 64)
        self.assertIn("changed since", stale["reason"])
        orphan = self.submit(self.pos, "PROVED", expected_sha256=pos_hash, proof="theorem claim : Claim := sorry")  # fmt: skip
        self.assertIn("only valid with use_goal_certificate", orphan["reason"])
        mixed = self.submit(self.pos, "PROVED", use_goal_certificate=True, proof="x")
        self.assertIn("excludes an inline proof", mixed["reason"])
        unresolved = self.submit(self.pos, "UNRESOLVED", use_goal_certificate=True, summary="s")
        self.assertFalse(unresolved["accepted"])
        for r in (opened, stale, orphan, mixed, unresolved):
            self.assertNotIn("log", r["details"])  # no comparator ran

    def test_4_required_equivalence(self) -> None:
        r = self.submit(self.equiv, "PROVED", use_goal_certificate=True)
        self.assertFalse(r["accepted"])
        self.assertIn("second-formalization equivalence", r["reason"])

    def test_5_modified_dependency_and_injected_sorry(self) -> None:
        before = self.cert(self.pos)["sha256"]
        db = board.connect()
        original = board.lemma_row(self.helper)["lean_source"]
        try:
            db.execute(
                "UPDATE lemmas SET lean_source = ? WHERE id = ?",
                (original + "\n-- edited", self.helper),
            )
            r = self.submit(self.pos, "PROVED", use_goal_certificate=True, expected_sha256=before)
            self.assertIn("changed since", r["reason"])
            db.execute(
                "UPDATE lemmas SET lean_source = ? WHERE id = ?",
                ("theorem add_zero_helper (n : ℕ) : n + 0 = n := sorry", self.helper),
            )
            r = self.submit(self.pos, "PROVED", use_goal_certificate=True)
            self.assertIn("forbidden in a certificate: `sorry`", r["reason"])
            db.execute("UPDATE lemmas SET status = 'open' WHERE id = ?", (self.helper,))
            r = self.submit(self.pos, "PROVED", use_goal_certificate=True)
            self.assertIn("is not proved", r["reason"])
        finally:
            db.execute(
                "UPDATE lemmas SET lean_source = ?, status = 'proved' WHERE id = ?",
                (original, self.helper),
            )

    def test_6_comparator_rejects_despite_matching_digest(self) -> None:
        db = board.connect()
        original = board.lemma_row(self.helper)["lean_source"]
        try:  # a source that never checked: false in Lean, yet hashed consistently
            db.execute(
                "UPDATE lemmas SET lean_source = ? WHERE id = ?",
                ("theorem add_zero_helper (n : ℕ) : n + 0 = n := Nat.zero_add n", self.helper),
            )
            digest = self.cert(self.pos)["sha256"]
            r = self.submit(self.pos, "PROVED", use_goal_certificate=True, expected_sha256=digest)
            self.assertFalse(r["accepted"], r)
            self.assertIn("comparator rejected", r["reason"])
            self.assertTrue(Path(r["details"]["log"]).exists())
        finally:
            db.execute("UPDATE lemmas SET lean_source = ? WHERE id = ?", (original, self.helper))

    def test_7_standalone_witness_replay(self) -> None:
        r = self.submit(self.witness, "DISPROVED", witness={"n": 7})
        self.assertTrue(r["accepted"], r)
        self.assertIn("replayed", r["reason"])
        r = self.submit(self.witness, "DISPROVED", witness={"n": 7}, use_goal_certificate=True)
        self.assertFalse(r["accepted"])


if __name__ == "__main__":
    unittest.main()
