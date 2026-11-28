"""I.12: decision gate for a second, LTS-pinned Lean project.

The gate is closed on the data H has produced (one qualifying problem), so the enabled path
(setup-wsl.sh lts_project, `lts check/probe --project target`) is not built or provisioned;
these tests cover the decision itself and the real H journals."""

from __future__ import annotations

import json
import os
import unittest
from pathlib import Path

import _support as S

from lemmata_mcp import lts_target


def journal(pid: str, at: float, status: str = "accepted", drift: str = "none", **first) -> dict:
    return {
        "problem_id": pid, "submission_id": 1, "proof_sha256": "p" * 64,
        "first_check": {"status": status, "drift_class": drift, "at": at, "lint_ok": True,
                        "adapter": False, "toolchain": "leanprover/lean4:v4.33.1",
                        "catalog_fc_rev": "9097e2f9", **first},
    }  # fmt: skip


def ok(n: int, start: int = 0) -> list[dict]:
    return [journal(f"P{i}", float(i)) for i in range(start, start + n)]


def drifted(pid: str, at: float) -> dict:
    return journal(pid, at, "rejected", "confirmed: dsimp made no progress", drift_reason="dsimp")


class TargetGate(unittest.TestCase):
    def test_insufficient_below_ten(self) -> None:
        d = lts_target.decide([drifted("A", 0), drifted("B", 1), *ok(7, 2)])
        self.assertEqual((d["decision"], d["numerator_denominator"]), ("insufficient sample", "2/9"))  # fmt: skip
        self.assertFalse(d["provisioned"])

    def test_one_in_ten_keeps_target_check(self) -> None:
        d = lts_target.decide([drifted("A", 0), *ok(9, 1)])
        self.assertEqual((d["decision"], d["drift"]), ("keep target check only", 1))

    def test_two_in_ten_enables(self) -> None:
        d = lts_target.decide([drifted("A", 0), drifted("B", 1), *ok(8, 2), drifted("Z", 99)])
        self.assertEqual((d["decision"], d["drift"], d["beyond_window"]), ("enable", 2, 1))
        self.assertFalse(d["provisioned"])  # enabling is a scheduling decision, never automatic

    def test_repeated_attempts_count_once(self) -> None:
        same = [drifted("A", 0), drifted("A", 5), drifted("A", 6)]
        d = lts_target.decide([*same, *ok(9, 1)])
        self.assertEqual((d["sample_size"], d["drift"]), (10, 1))

    def test_exclusions_listed_not_counted(self) -> None:
        noisy = [
            journal("F", 0, "fault", "fault", reason="formal-conjectures at x"),
            journal("W", 1, "fault", "wrong_fc"),
            journal("L", 2, "rejected", "lint", lint_ok=False),
            journal("T", 3, "rejected", "timeout"),
            journal("D", 4, "rejected", "unconfirmed", adapter=True),
            {"problem_id": "N", "first_check": None},
        ]
        d = lts_target.decide([*noisy, *ok(9, 10)])
        self.assertEqual(d["decision"], "insufficient sample")
        self.assertEqual({e["problem_id"] for e in d["exclusions"]}, {"F", "W", "L", "T", "D", "N"})
        u = lts_target.decide([journal("U", 0, "rejected", "unconfirmed"), *ok(9, 1)])
        self.assertEqual((u["sample_size"], u["drift"]), (10, 0))  # unconfirmed is not drift

    def test_catalog_revision_change_keeps_one_per_problem(self) -> None:
        records = [journal(f"P{i}", float(i), catalog_fc_rev="aaaa" if i < 5 else "bbbb") for i in range(10)]  # fmt: skip
        d = lts_target.decide(records)
        self.assertEqual({s["catalog_fc_rev"] for s in d["sample"]}, {"aaaa", "bbbb"})
        self.assertEqual(d["sample_size"], 10)

    def test_real_h_records(self) -> None:
        """The journals H actually produced: the installed state, plus the isolated A100800
        acceptance run's journal when LEMMATA_H_JOURNALS points at it."""
        records = lts_target.load(S.REAL / "state" / "lts")
        extra = os.environ.get("LEMMATA_H_JOURNALS")
        if extra:
            records += lts_target.load(Path(extra))
        d = lts_target.decide(records)
        print("\n  #12 decision on H records:", json.dumps({k: d[k] for k in ("decision", "numerator_denominator", "exclusions")}))  # fmt: skip
        self.assertEqual(d["decision"], "insufficient sample")
        out = S.cli_json("lts", "decide", "--journals", extra or str(S.REAL / "state" / "lts"))
        self.assertEqual(out["decision"], "insufficient sample")

    @unittest.skip("gate closed (insufficient sample): lts_project is not provisioned")
    def test_enabled_path_setup_and_probe(self) -> None:
        """Bad pin, interrupted setup, unsupported plugin, `lts probe/check --project target`."""


if __name__ == "__main__":
    unittest.main()
