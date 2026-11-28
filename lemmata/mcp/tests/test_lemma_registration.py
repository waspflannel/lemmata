"""G.7: check and register a lemma in one call; dependency order and declaration index."""

from __future__ import annotations

import threading
import unittest

import _support as S

from lemmata_mcp import board
from lemmata_mcp import lean_server as L


def legacy(problem: str, name: str, source: str, deps: list[int]) -> int:
    """A proved row as older registrations stored it (deps one level deep)."""
    db = board.connect()
    lemma_id = board.add_lemma(problem, name, name, None, deps, "legacy", db)
    board.update_lemma(lemma_id, db, status="proved", lean_source=source)
    return lemma_id


def rows_named(problem: str, name: str) -> list:
    return (
        board.connect()
        .execute("SELECT * FROM lemmas WHERE problem = ? AND name = ?", (problem, name))
        .fetchall()
    )


class Registration(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.cid = S.freeze_checked("registration", "∀ n : ℕ, n + 0 = n")

    @classmethod
    def tearDownClass(cls) -> None:
        S.stop_repl()

    def test_concurrent_identical_requests_yield_one_id(self) -> None:
        code = "theorem twice_two : 2 * 2 = 4 := by norm_num"
        out: list[dict] = []

        def go() -> None:
            out.append(L.register_lemma(code=code, problem=self.cid, name="twice_two", informal="2·2=4"))  # fmt: skip

        threads = [threading.Thread(target=go) for _ in range(2)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertTrue(all(r["registered"] for r in out), out)
        self.assertEqual(len({r["lemma_id"] for r in out}), 1)
        self.assertEqual(sorted(r["created"] for r in out), [False, True])
        self.assertEqual(len(rows_named(self.cid, "twice_two")), 1)

    def test_invalid_code_rolls_back(self) -> None:
        r = L.register_lemma(code="theorem bad_one : 1 = 2 := rfl", problem=self.cid, name="bad_one", informal="no")  # fmt: skip
        self.assertFalse(r["registered"])
        self.assertEqual(rows_named(self.cid, "bad_one"), [])
        found = board.connect().execute("SELECT 1 FROM project_decls WHERE name = 'bad_one'")
        self.assertIsNone(found.fetchone())
        r = L.register_lemma(code="theorem sneaky : 1 = 1 := sorry", problem=self.cid, name="sneaky", informal="x")  # fmt: skip
        self.assertIn("forbidden", r["reason"])
        self.assertEqual(rows_named(self.cid, "sneaky"), [])

    def test_old_id_path(self) -> None:
        lemma_id = board.lemma_add(self.cid, "old style", "1 + 1 = 2")["id"]
        r = L.register_lemma(lemma_id, "theorem old_style : 1 + 1 = 2 := rfl")  # positional
        self.assertTrue(r["registered"], r)
        self.assertEqual(r["lemma_id"], lemma_id)
        self.assertFalse(r["created"])
        self.assertEqual(board.lemma_row(lemma_id)["status"], "proved")
        again = L.register_lemma(lemma_id, "theorem old_style : 1 + 1 = 2 := rfl")
        self.assertEqual((again["registered"], again["created"]), (True, False))
        r = L.register_lemma(lemma_id, "theorem old_style : 1 + 1 = 2 := rfl", problem="ffffffffffffffff")  # fmt: skip
        self.assertIn("belongs to", r["reason"])

    def test_name_and_type_mismatch(self) -> None:
        r = L.register_lemma(code="theorem other_name : 1 = 1 := rfl", problem=self.cid, name="not_here", informal="x")  # fmt: skip
        self.assertIn("not declared", r["reason"])
        self.assertEqual(rows_named(self.cid, "not_here"), [])
        code = "theorem three : 1 + 2 = 3 := rfl"
        r = L.register_lemma(code=code, problem=self.cid, name="three", informal="3", lean_statement="1 = 3")  # fmt: skip
        self.assertIn("does not have type", r["reason"])
        self.assertEqual(rows_named(self.cid, "three"), [])
        r = L.register_lemma(code=code, problem=self.cid, name="three", informal="3", lean_statement="1 + 2 = 3")  # fmt: skip
        self.assertTrue(r["registered"], r)
        self.assertEqual(board.lemma_row(r["lemma_id"])["lean_statement"], "1 + 2 = 3")

    def test_dependency_edits(self) -> None:
        base = L.register_lemma(code="theorem base_l : 3 = 3 := rfl", problem=self.cid, name="base_l", informal="3=3")  # fmt: skip
        user = L.register_lemma(code="theorem user_l : 3 = 3 := base_l", problem=self.cid, name="user_l", informal="3=3", use_lemmas=[base["lemma_id"]])  # fmt: skip
        self.assertTrue(user["registered"], user)
        changed = L.register_lemma(base["lemma_id"], "theorem base_l : 3 = 3 := by rfl")
        self.assertIn("depend on it", changed["reason"])
        self.assertEqual(board.lemma_row(base["lemma_id"])["lean_source"], "theorem base_l : 3 = 3 := rfl")  # fmt: skip
        prepared, _ = L.prepare_checked("theorem user_m : 3 = 3 := base_l", self.cid, [base["lemma_id"]], 60)  # fmt: skip
        db = board.connect()
        db.execute("UPDATE lemmas SET lean_source = lean_source || ' ' WHERE id = ?", (base["lemma_id"],))  # fmt: skip
        with self.assertRaisesRegex(ValueError, "changed during the check"):
            L.revalidate(db, prepared)
        db.execute("UPDATE lemmas SET lean_source = rtrim(lean_source) WHERE id = ?", (base["lemma_id"],))  # fmt: skip

    def test_protected_goal_rows(self) -> None:
        lemma_id = board.add_lemma(self.cid, "goal_99_closed", "g", "g", [], board.GOAL_OWNER)
        r = L.register_lemma(lemma_id, "theorem goal_99_closed : True := trivial")
        self.assertIn("goal tree", r["reason"])
        r = L.register_lemma(code="theorem x1 : True := trivial", problem=self.cid, name="x1", informal="t", owner=board.GOAL_OWNER)  # fmt: skip
        self.assertIn("reserved", r["reason"])

    def test_three_level_legacy_diamond_and_cycle(self) -> None:
        a = legacy(self.cid, "lvlA", "theorem lvlA : 1 = 1 := rfl", [])
        b = legacy(self.cid, "lvlB", "theorem lvlB : 1 = 1 := lvlA", [a])
        c = legacy(self.cid, "lvlC", "theorem lvlC : 1 = 1 := lvlB", [b])
        r = L.check("theorem lvlD : 1 = 1 := lvlC", use_lemmas=[c])  # only the parent given
        self.assertTrue(r["ok"], r)
        b2 = legacy(self.cid, "lvlB2", "theorem lvlB2 : 1 = 1 := lvlA", [a])
        d = legacy(self.cid, "lvlD2", "theorem lvlD2 : 1 = 1 := lvlB2", [b, b2])
        self.assertEqual(board.lemma_chain([d]), [a, b, b2, d])  # shared ancestor once
        r = L.check("theorem lvlE : 1 = 1 := lvlD2", use_lemmas=[d])
        self.assertTrue(r["ok"], r)
        x = legacy(self.cid, "cycX", "theorem cycX : 1 = 1 := rfl", [])
        y = legacy(self.cid, "cycY", "theorem cycY : 1 = 1 := rfl", [x])
        board.connect().execute("UPDATE lemmas SET deps = ? WHERE id = ?", (f"[{y}]", x))
        with self.assertRaisesRegex(ValueError, "cycle"):
            board.lemma_chain([x])
        r = L.register_lemma(code="theorem cycZ : 1 = 1 := rfl", problem=self.cid, name="cycZ", informal="z", use_lemmas=[x])  # fmt: skip
        self.assertIn("cycle", r["reason"])
        self.assertEqual(rows_named(self.cid, "cycZ"), [])


class Stdio(unittest.TestCase):
    """Over MCP stdio, after the in-process REPL is gone (one REPL at a time)."""

    def test_register_find_and_reuse(self) -> None:
        cid = S.freeze_checked("registration stdio", "∀ n : ℕ, n * 1 = n")
        other = S.freeze_checked("registration other", "∀ n : ℕ, 1 * n = n")
        code = "theorem mul_one_helper (n : ℕ) : n * 1 = n := Nat.mul_one n"
        first = board.connect().execute("SELECT COALESCE(MAX(id), 0) + 1 FROM lemmas").fetchone()[0]
        reg, dup, dependent = S.call_tools(
            "lean",
            [
                ("register_lemma", {"problem": cid, "name": "mul_one_helper", "informal": "n·1=n", "code": code}),
                ("register_lemma", {"problem": other, "name": "mul_one_helper", "informal": "n·1=n", "code": code}),
                ("check", {"code": "theorem use_it : 5 * 1 = 5 := mul_one_helper 5", "use_lemmas": [first]}),
            ],
        )  # fmt: skip
        self.assertTrue(reg["registered"] and reg["created"], reg)
        self.assertTrue(dup["registered"], dup)
        self.assertEqual(reg["lemma_id"], first)
        self.assertTrue(dependent["ok"], dependent)
        info, hits = S.call_tools(
            "library",
            [("decl_info", {"names": ["mul_one_helper"]}),
             ("search_decls", {"query": "mul_one_helper", "limit": 5})],
        )  # fmt: skip
        self.assertTrue(info[0]["ambiguous"], info)  # same name in two challenges
        self.assertEqual(sorted(x["lemma_id"] for x in info[0]["candidates"]), sorted([reg["lemma_id"], dup["lemma_id"]]))  # fmt: skip
        project = [h for h in hits if h.get("problem")]
        self.assertEqual({h["problem"] for h in project}, {cid, other})


if __name__ == "__main__":
    unittest.main()
