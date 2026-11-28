"""G.5: local name help (docstring index, unknown-name hints, deprecations, batch lookup).

Run with the network disabled, e.g. under
  systemd-run --user --wait --pipe -p RestrictAddressFamilies=AF_UNIX -- <python> -m unittest ...
setUpClass rebuilds the declaration index into the test home with
`FORCE=1 bash lemmata/mcp/setup-wsl.sh index` (DumpDecls over Mathlib: several minutes)."""

from __future__ import annotations

import json
import os
import socket
import sqlite3
import subprocess
import tomllib
import unittest

import _support as S

from lemmata_mcp import __main__ as entry
from lemmata_mcp import lean_server as L
from lemmata_mcp import library_server as Lib


class NameHelp(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.offline = True
        try:
            socket.create_connection(("1.1.1.1", 443), timeout=3).close()
            cls.offline = False
        except OSError:
            pass
        if os.environ.get("LEMMATA_SKIP_INDEX_BUILD") != "1":
            proc = subprocess.run(
                ["bash", str(S.REPO / "lemmata" / "mcp" / "setup-wsl.sh"), "index"],
                env={**S.ENV, "FORCE": "1"}, capture_output=True, text=True, timeout=7200,
            )  # fmt: skip
            assert proc.returncode == 0, proc.stdout[-3000:] + proc.stderr[-3000:]
        assert not (S.HOME / "index" / "decls.db").is_symlink(), "index was not rebuilt here"
        Lib._index.cache_clear()
        Lib._index_version.cache_clear()

    @classmethod
    def tearDownClass(cls) -> None:
        S.stop_repl()

    def test_0_network_is_disabled(self) -> None:
        if os.environ.get("LEMMATA_REQUIRE_OFFLINE") == "1":
            self.assertTrue(self.offline, "run this file with the network disabled")
        disabled = set(entry.LEAN_LSP_DISABLED)
        self.assertTrue({"lean_leansearch", "lean_leanfinder", "lean_state_search", "lean_hammer_premise"} <= disabled)  # fmt: skip
        config = tomllib.loads((S.REPO / "lemmata" / "config" / "lemmata.config.toml").read_text(encoding="utf-8"))  # fmt: skip
        self.assertFalse(any(t.split("/")[-1] in disabled for t in config["lemmata"]["allowed_tools"]))  # fmt: skip

    def test_1_doc_only_search_and_versioned_index(self) -> None:
        self.assertEqual(Lib._index_version(), 2)
        hits = Lib.search_decls("whose only divisors", 10, include_project=False)
        doc_only = [
            h for h in hits
            if "whose" in h.get("doc", "") and "whose" not in (h["name"] + h["type"]).lower()
        ]  # fmt: skip
        self.assertTrue(doc_only, hits)
        self.assertLessEqual(len(Lib.search_decls("prime dvd mul", 7)), 7)
        self.assertEqual(Lib.decl_info(["Nat.Prime"])[0]["name"], "Nat.Prime")

    def test_2_old_index_still_searches(self) -> None:
        old = S.HOME / "scratch" / "old-decls.db"
        db = sqlite3.connect(old)
        db.executescript(
            "CREATE VIRTUAL TABLE decls USING fts5(name, kind UNINDEXED, module UNINDEXED,"
            " type, revision UNINDEXED);"
            "CREATE TABLE names (name TEXT PRIMARY KEY, rowid_ INTEGER);"
        )
        db.execute("INSERT INTO decls VALUES ('Nat.add_comm', 'theorem', 'Init.Core', '∀ (n m : ℕ), n + m = m + n', 'x')")  # fmt: skip
        db.execute("INSERT INTO names SELECT name, rowid FROM decls")
        db.commit()
        db.close()
        saved = Lib.INDEX_DB
        try:
            Lib.INDEX_DB = old
            Lib._index.cache_clear()
            Lib._index_version.cache_clear()
            hits = Lib.search_decls("add_comm", 5, include_project=False)
            self.assertEqual(hits[0]["name"], "Nat.add_comm")
            self.assertIn("rebuild", hits[0]["doc_index"])
            self.assertEqual(
                Lib.decl_info(["Nat.add_comm"])[0]["type"], "∀ (n m : ℕ), n + m = m + n"
            )
        finally:
            Lib.INDEX_DB = saved
            Lib._index.cache_clear()
            Lib._index_version.cache_clear()

    def test_3_typo_gets_three_real_candidates(self) -> None:
        r = L.check("example : 2 * 3 = 3 * 2 := Nat.mul_comn 2 3")
        self.assertFalse(r["ok"])
        self.assertTrue(r["errors"])  # the original diagnostic stays
        hint = r["name_hints"][0]
        self.assertEqual(hint["name"], "Nat.mul_comn")
        self.assertEqual(len(hint["suggestions"]), 3)
        names = [s["name"] for s in hint["suggestions"]]
        self.assertIn("Nat.mul_comm", names)
        self.assertTrue(all(s["type"] and s["import"].startswith("import ") for s in hint["suggestions"]))  # fmt: skip
        print("\n  suggestions:", names)

    def test_4_deprecation_folded_with_positions(self) -> None:
        code = (
            "example (p : Prop) [Decidable p] (h : p) (a b : ℕ) : (if p then a else b) = a := by\n"
            "  rw [if_pos h]\n\n"
            "example (p : Prop) [Decidable p] (h : p) (a b : ℕ) : (if p then a else b) = a := by\n"
            "  rw [if_pos h]\n"
        )
        r = L.check(code)
        self.assertTrue(r["ok"], r)  # warnings never change ok
        dep = [d for d in r["deprecations"] if d["old"] == "if_pos"]
        self.assertEqual(len(dep), 1)
        self.assertEqual(dep[0]["count"], 2)
        self.assertEqual([p[0] for p in dep[0]["positions"]], [2, 5])
        self.assertTrue(dep[0]["new"])
        self.assertFalse(any("deprecated" in w["text"] for w in r["warnings"]))

    def test_5_lookup_mixed_and_matches_check(self) -> None:
        names = ["Nat.add_comm", "Nat.mul_comn", "Nat.add_comm\n#eval 1", "x; #exit", "Nat.succ_le_of_lt"]  # fmt: skip
        out = L.lookup(names)
        self.assertEqual([o["name"] for o in out], names)
        self.assertEqual([o["found"] for o in out], [True, False, False, False, True])
        self.assertTrue(out[1]["suggestions"])
        self.assertIn("not a qualified", out[2]["error"])
        self.assertIn("not a qualified", out[3]["error"])
        direct = L.check("#check @Nat.add_comm")
        self.assertEqual(out[0]["type"], " ".join(direct["infos"][0]["text"].split()))
        with self.assertRaises(ValueError):
            L.lookup([f"Nat.x{i}" for i in range(33)])
        print("\n  lookup:", json.dumps(out[0], ensure_ascii=False))


if __name__ == "__main__":
    unittest.main()
