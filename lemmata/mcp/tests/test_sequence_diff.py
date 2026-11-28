"""G.9: indexed Lean / Sage / OEIS b-file comparison (advisory, never a verdict)."""

from __future__ import annotations

import hashlib
import unittest

import _support as S

from lemmata_mcp import verdict_server

PREAMBLE = """\
def sqr (n : ℕ) : ℕ := n ^ 2

def big (n : ℕ) : ℕ := 2 ^ (64 + n)

noncomputable def ncf (n : ℕ) : ℕ := Classical.choose (⟨n, rfl⟩ : ∃ m, m = n)
"""
SQ = "def term(n):\n    return n^2\n"
BIG = "def term(n):\n    return 2^(64 + n)\n"


def bfile(number: int, lines: list[str]) -> str:
    """Write a fixture b-file into the test home's OEIS cache; returns its sha256."""
    data = ("\n".join(lines) + "\n").encode()
    (S.HOME / "oeis" / "bfiles" / f"b{number:06d}.txt").write_bytes(data)
    return hashlib.sha256(data).hexdigest()


class SequenceDiff(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.cid = S.freeze_checked("sequence fixture", "∀ n : ℕ, sqr n = n * n", PREAMBLE)
        squares = [f"{n} {n * n}" for n in range(1, 61)]
        cls.sq_sha = bfile(990001, ["# fixture: n^2, offset 1", *squares])
        bfile(990002, [f"{n} {2 ** (64 + n)}" for n in range(0, 30)])
        bfile(990003, [x for x in squares if not x.startswith("5 ")])  # hole at 5
        bfile(990004, [("7 50" if x.startswith("7 ") else x) for x in squares])  # wrong at 7

    def test_all_cases_over_stdio(self) -> None:
        before = verdict_server.connect().execute("SELECT COUNT(*) FROM submissions").fetchone()[0]
        base = {"problem": self.cid, "lean_name": "sqr", "sage_code": SQ, "timeout_s": 120}
        calls = [
            {**base, "oeis_id": "A990001"},
            {**base, "oeis_id": "A990001", "start": 5, "count": 10},
            {**base, "lean_name": "big", "sage_code": BIG, "oeis_id": "A990002"},
            {**base, "oeis_id": "A990003", "count": 10},
            {**base, "oeis_id": "A990004", "count": 10},
            {**base, "lean_name": "ncf", "oeis_id": "A990001", "count": 5},
            {
                **base,
                "sage_code": "def term(n):\n    while True:\n        pass\n",
                "oeis_id": "A990001",
                "count": 5,
                "timeout_s": 45,
            },
            {**base, "oeis_id": "A999999", "count": 5},
        ]
        match, shifted, large, hole, wrong, noncomp, slow, missing = S.call_tools(
            "compute", [("sequence_diff", c) for c in calls]
        )
        self.assertEqual(match["status"], "match", match)
        self.assertEqual(match["start"], 1)  # the b-file's first index
        self.assertEqual(match["bfile_sha256"], self.sq_sha)
        self.assertEqual(match["rows"][2], {"index": 3, "lean": "9", "sage": "9", "oeis": "9"})
        self.assertEqual(len(match["rows"]), 20)

        self.assertEqual(shifted["status"], "match", shifted)
        self.assertEqual([r["index"] for r in shifted["rows"]], list(range(5, 15)))

        self.assertEqual(large["status"], "match", large)
        self.assertEqual(large["rows"][19]["lean"], str(2 ** (64 + 19)))

        self.assertEqual(hole["status"], "incomplete", hole)
        gap = next(r for r in hole["rows"] if r["index"] == 5)
        self.assertEqual((gap["lean"], gap["sage"], gap["oeis"]), ("25", "25", None))
        self.assertIsNone(hole["first_difference"])

        self.assertEqual(wrong["status"], "mismatch", wrong)
        self.assertEqual(wrong["first_difference"], {"index": 7, "lean": "49", "sage": "49", "oeis": "50"})  # fmt: skip

        self.assertEqual(noncomp["status"], "incomplete", noncomp)
        self.assertTrue(noncomp["lean_unavailable"])
        self.assertTrue(all(r["lean"] is None for r in noncomp["rows"]))
        self.assertTrue(all(r["sage"] is not None for r in noncomp["rows"]))

        self.assertEqual(slow["status"], "incomplete", slow)
        self.assertIn("sage", slow["errors"])
        self.assertTrue(all(r["sage"] is None for r in slow["rows"]))

        self.assertEqual(missing["status"], "incomplete")
        self.assertIn("not cached", missing["errors"]["oeis"])
        after = verdict_server.connect().execute("SELECT COUNT(*) FROM submissions").fetchone()[0]
        self.assertEqual(after, before)  # advisory only
        print("\n  rows:", match["rows"][:3], "elapsed_ms", match["elapsed_ms"])


if __name__ == "__main__":
    unittest.main()
