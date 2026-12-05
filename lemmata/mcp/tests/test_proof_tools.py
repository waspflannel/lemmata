import json
import time
import unittest
from contextlib import closing
from typing import ClassVar

import _support as S
from test_round_control import make_tree

from lemmata_mcp import board, story
from lemmata_mcp.compute_server import witness_search


class ProofGap(unittest.TestCase):
    def test_live_frontier_and_evidence(self):
        problem = S.freeze_fixture("gap monitor", "True ∨ True")
        start = S.call_tool(
            "whiteboard",
            "proof_gap",
            {
                "problem": problem,
                "proposed_statement": "True   ∨ True",
            },
        )
        root = start["open_goals"][0]["id"]
        self.assertEqual(start["proposed_repeats"], [root])
        self.assertIsNone(start["frontier_changed"])
        _, left, right = make_tree(problem)
        split = S.cli_json("goals", "gap", problem, "--previous", start["checkpoint"])
        self.assertTrue(split["frontier_changed"])
        self.assertEqual({g["id"] for g in split["open_goals"]}, {left, right})
        doc = story.start(problem, left, None, "one scenario")["story"]
        doc["lemmas"] = [{"id": "P1", "statement": split["open_goals"][0]["lean_statement"]}]
        with closing(board.connect()) as db:
            db.execute("UPDATE stories SET doc=? WHERE problem=?", (json.dumps(doc), problem))
            lemma = board.add_lemma(problem, "helper", "helpful fact", "True", [], None, db)
            db.execute(
                "UPDATE lemmas SET status='proved', updated_at=? WHERE id=?", (time.time(), lemma)
            )
        same = board.proof_gap(
            problem, split["checkpoint"], split["open_goals"][0]["lean_statement"]
        )
        self.assertEqual(same["proposed_repeats"], [left])
        self.assertFalse(same["frontier_changed"])
        self.assertEqual(same["latest_checked"]["id"], lemma)
        self.assertTrue(same["story_steps"][0]["repeats_anchor"])
        self.assertEqual(same["story_steps"][0]["scenario"], "one scenario")


class WitnessSearch(unittest.TestCase):
    variables: ClassVar = [{"name": "n", "type": "nat"}]
    false = "def hypotheses(n): return [n > 0]\ndef conclusion(n): return n != 3"
    true = "def hypotheses(n): return n > 0\ndef conclusion(n): return 1 / n > 0"

    def test_mcp_frozen_witness_saved_and_changed_predicate(self):
        problem = S.freeze_fixture("search", "True", predicate=self.false, variables=self.variables)
        args = {"problem": problem, "max_bound": 4}
        fresh, saved, changed = S.call_tools(
            "compute",
            [
                ("witness_search", args),
                ("witness_search", args),
                ("witness_search", {**args, "predicate": self.true, "variables": self.variables}),
            ],
        )
        self.assertEqual(fresh["witness"], {"n": 3})
        self.assertTrue(fresh["certificate"]["replayed"])
        self.assertEqual(fresh["scope"]["source"], "frozen_predicate")
        self.assertEqual(saved["origin"], "saved_example")
        self.assertEqual(changed["outcome"], "no_witness_in_domain")
        self.assertEqual(changed["certificate"]["evaluated"], 5)
        gap = board.proof_gap(problem)
        self.assertEqual(gap["latest_counterexample"]["id"], saved["coverage_id"])

    def test_labelled_graph_scope(self):
        args = {"variables": [{"name": "H", "type": "graph6"}], "max_bound": 3}
        pred = "def hypotheses(H): return True\ndef conclusion(H): return len(H) == 3"
        result = witness_search(predicate=pred, **args)
        direct = witness_search(predicate=pred, replay_only=True, **args)
        self.assertEqual(result["certificate"], direct["certificate"])
        self.assertEqual(result["certificate"]["evaluated"], 8)
        hit = witness_search(predicate=pred.replace("len(H) == 3", "not H.has_edge(0, 2)"), **args)
        self.assertEqual(hit["outcome"], "lemma_refuted")
        self.assertTrue(hit["certificate"]["replayed"])

    def test_search_candidate_requires_strict_replay(self):
        problem = S.freeze_fixture("candidate validation", "False ∨ True")
        lemma = board.add_lemma(problem, "candidate", "a proposed lemma", None, [], None)
        bad = witness_search(
            "def hypotheses(n): return True\ndef conclusion(n): return 0",
            self.variables,
            max_bound=2,
            problem=problem,
            lemma_id=lemma,
        )
        self.assertEqual((bad["outcome"], bad["phase"]), ("error", "witness_replay"))
        self.assertNotIn("certificate", bad)
        before = board.lemma_row(lemma)["status"]
        checked = witness_search(
            self.false, self.variables, max_bound=3, problem=problem, lemma_id=lemma
        )
        self.assertEqual(checked["outcome"], "lemma_refuted")
        self.assertEqual(board.lemma_row(lemma)["status"], before)

    def test_signed_mixed_box(self):
        result = witness_search(
            "def hypotheses(x,y): return True\ndef conclusion(x,y): return x >= -1 and y > 0",
            [{"name": "x", "type": "int", "min": -1}, {"name": "y", "type": "pos"}],
            max_bound=2,
        )
        self.assertEqual(result["certificate"]["evaluated"], 8)

    def test_explicit_rational_and_empty_box(self):
        pred = "def hypotheses(x): return True\ndef conclusion(x): return x * 3 != 1"
        rational = witness_search(pred, [{"name": "x", "type": "rat"}], cases=[{"x": "1/3"}])
        self.assertEqual(rational["witness"], {"x": "1/3"})
        empty = witness_search(
            "def hypotheses(a,b): return True\ndef conclusion(a,b): return False",
            [{"name": name, "min": 5} for name in ["a", "b"]],
            max_bound=1,
        )
        self.assertEqual(empty["certificate"]["evaluated"], 0)

    def test_failure_and_budget_never_certify(self):
        for pred, outcome in [
            ("def hypotheses(n): return True\ndef conclusion(n): return 0", "error"),
            ("def hypotheses(n): return True\ndef conclusion(n): return 1/0", "error"),
            ("def hypotheses(n):\n while True: pass\ndef conclusion(n): return False", "timed_out"),
        ]:
            with self.subTest(outcome=outcome, pred=pred):
                res = witness_search(pred, self.variables, cases=[{"n": 0}], timeout_s=1)
                self.assertEqual(res["outcome"], outcome)
                self.assertNotIn("certificate", res)
