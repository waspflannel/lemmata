import unittest
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing

import _support as S
from test_round_control import make_tree

from lemmata_mcp import board, story


class StoryCoordination(unittest.TestCase):
    def test_parallel_scenarios_resume_independently_on_a_legacy_board(self):
        problem = S.freeze_fixture("parallel stories", "True ∧ True")
        root = board.ensure_root(problem, "fixture root")
        legacy = story.start(problem, root, None)["story"]["story_no"]
        with closing(board.connect()) as db:
            db.execute("DROP INDEX stories_active_scenario")
            db.execute("CREATE UNIQUE INDEX stories_active ON stories(problem) WHERE status='active'")
            db.execute("UPDATE stories SET doc=json_remove(doc, '$.scenario') WHERE problem=?", (problem,))

        names = ["clocks", "surveyors", "clocks", "surveyors"]
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(lambda name: story.start(problem, root, None, name), names))
        self.assertEqual(sum(not result["resumed"] for result in results), 2)
        ids = [result["story"]["story_no"] for result in results]
        self.assertEqual(ids[:2], ids[2:])
        self.assertEqual(len({legacy, *ids}), 3)
        self.assertEqual(story.start(problem, root, None)["story"]["story_no"], legacy)
        self.assertEqual(len(story.read(problem, None)["stories"]), 3)

    def test_split_preserves_the_original_story_target(self):
        problem = S.freeze_fixture("split during story", "True")
        root = board.ensure_root(problem, "fixture root")
        first = story.start(problem, root, None)["story"]
        _, child, _ = make_tree(problem)
        resumed = story.start(problem, child, None)
        self.assertTrue(resumed["resumed"])
        self.assertEqual(resumed["story"], first)
        result = story.update(problem, 1, first["revision"], {"story": {"setting": "Tickets"}})
        self.assertEqual(result["summary"]["status"], "active")
        self.assertEqual(result["summary"]["goal_id"], root)

    def test_superseded_story_leaves_room_for_another_open_goal(self):
        problem = S.freeze_fixture("resolved during story", "False")
        _, child, sibling = make_tree(problem)
        story.start(problem, child, None)
        db = board.connect()
        db.execute("UPDATE goals SET status = 'closed' WHERE id = ?", (child,))
        db.close()
        ended = story.update(problem, 1, 1, {"story": {"setting": "Tickets"}})
        self.assertEqual(ended["summary"]["status"], "superseded")
        second = story.start(problem, sibling, None)["story"]
        self.assertEqual((second["story_no"], second["goal_id"]), (2, sibling))
