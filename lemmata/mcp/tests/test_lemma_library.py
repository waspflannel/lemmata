"""I.11: importable cross-problem lemma modules (export, reuse, frozen import, comparator)."""

from __future__ import annotations

import json
import unittest
from pathlib import Path

import _support as S
from test_lemma_registration import legacy

from lemmata_mcp import board, lemma_library, verdict_server

CARRY = "theorem carry_swap (a b : ℕ) : a + b + 1 = b + a + 1 := by omega"
SQUARE = "theorem sq_nonneg' (a : ℤ) : 0 ≤ a * a := mul_self_nonneg a"


class LemmaLibrary(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.a = S.freeze_checked("library A", "∀ n : ℕ, n + 0 = n", "def localDef (n : ℕ) : ℕ := n")  # fmt: skip
        cls.b = S.freeze_checked("library B", "∀ a b : ℕ, a + b + 1 = b + a + 1")
        cls.prefix_a = verdict_server._prefix(verdict_server._challenge(cls.a))

    @classmethod
    def tearDownClass(cls) -> None:
        S.stop_repl()

    def test_1_export_prefix_diamond_and_refusals(self) -> None:
        # Two historical rows with the same prefix pasted, whitespace varied.
        spaced = self.prefix_a.replace("\n", "\n\n").replace(" := ", "  :=  ")
        base = legacy(self.a, "carry_swap", self.prefix_a + "\n" + CARRY, [])
        other = legacy(self.a, "sq_nonneg'", spaced + "\n" + SQUARE, [])
        top = legacy(self.a, "carry_top", "theorem carry_top (a : ℕ) : a + 0 + 1 = 0 + a + 1 := carry_swap a 0", [base])  # fmt: skip
        diamond = legacy(self.a, "carry_both", "theorem carry_both : (1 : ℕ) + 2 + 1 = 2 + 1 + 1 := carry_swap 1 2", [top, base, other])  # fmt: skip
        out = S.cli_json("lemmas", "export", self.a, "--ids", str(diamond), "--module", "Carry")
        self.assertEqual(out["module"], "LemmataLibrary.Carry")
        self.assertEqual(sorted(out["source_ids"]), sorted([base, other, top, diamond]))
        source = Path(out["path"]).read_text(encoding="utf-8")
        self.assertEqual(source.count("theorem carry_swap"), 1)  # shared ancestor once
        self.assertNotIn("def Claim", source)  # no challenge definitions
        self.assertIn("LemmataLibrary.Carry.carry_swap", [d["name"] for d in out["decls"]])
        self.__class__.carry = out
        again = S.cli_json("lemmas", "export", self.a, "--ids", str(diamond), "--module", "Carry")
        self.assertEqual(again["sha256"], out["sha256"])  # identical content: same install
        # Same module name, different content: refused, never overwritten.
        clash = S.cli("lemmas", "export", self.a, "--ids", str(other), "--module", "Carry", check=False)  # fmt: skip
        self.assertIn("already", json.loads(clash.stdout)["reason"])
        local = legacy(self.a, "uses_claim", "theorem uses_claim : Claim := fun n => rfl", [])
        r = json.loads(S.cli("lemmas", "export", self.a, "--ids", str(local), "--module", "Local", check=False).stdout)  # fmt: skip
        self.assertIn("does not elaborate standalone", r["reason"])
        r2 = legacy(self.a, "uses_local", "theorem uses_local : localDef 1 = 1 := rfl", [])
        r = json.loads(S.cli("lemmas", "export", self.a, "--ids", str(r2), "--module", "Local2", check=False).stdout)  # fmt: skip
        self.assertIn("does not elaborate standalone", r["reason"])
        bad = legacy(self.a, "bad_ax", "axiom bad_ax : False", [])
        r = json.loads(S.cli("lemmas", "export", self.a, "--ids", str(bad), "--module", "Bad", check=False).stdout)  # fmt: skip
        self.assertIn("forbidden", r["reason"])
        listed = S.cli_json("lemmas", "list", "--query", "carry")
        self.assertEqual([m["sha256"] for m in listed], [out["sha256"]])
        hits = S.call_tool("library", "search_decls", {"query": "carry_swap", "limit": 10})
        lib = [h for h in hits if h.get("module") == "LemmataLibrary.Carry"]
        self.assertTrue(lib and lib[0]["import"] == "import LemmataLibrary.Carry" and lib[0]["sha256"] == out["sha256"])  # fmt: skip

    def test_2_stale_pin_and_tamper(self) -> None:
        digest = self.carry["sha256"]
        manifest = lemma_library.LIBRARY / digest / "manifest.json"
        original = manifest.read_bytes()
        try:
            data = json.loads(original)
            data["pin"] = "leanprover/lean4:v4.0.0|mathlib=old"
            manifest.write_text(json.dumps(data))
            with self.assertRaisesRegex(lemma_library.LibraryError, "do not match"):
                lemma_library.load(digest)
        finally:
            manifest.write_bytes(original)
        m = lemma_library.load(digest)
        # A correctly hashed module built for another pin is stale: refused.
        old = {k: v for k, v in json.loads(original).items() if k != "sha256"}
        old["pin"] = "leanprover/lean4:v4.0.0|mathlib=old"
        stale = lemma_library.digest_of(old, m["source"])
        lemma_library._install(stale, m["module"], m["source"], {**old, "sha256": stale})
        with self.assertRaisesRegex(lemma_library.LibraryError, "current pin"):
            lemma_library.load(stale)

    def test_3_use_in_b_then_comparator_without_a(self) -> None:
        digest = self.carry["sha256"]
        used = S.cli_json("lemmas", "use", self.b, "--sha256", digest)
        self.assertEqual(used["challenge_id"], self.b)
        S.stop_repl()
        # A's board goes away; B keeps only its own copy of the checked body.
        board.connect().execute("DELETE FROM project_decls WHERE lemma_id IN (SELECT id FROM lemmas WHERE problem = ?)", (self.a,))  # fmt: skip
        board.connect().execute("DELETE FROM lemmas WHERE problem = ?", (self.a,))
        prefix_b = verdict_server._prefix(verdict_server._challenge(self.b))
        body = board.lemma_sources(board.lemma_chain([used["lemma_id"]]), prefix_b)
        proof = body + "\n\ntheorem claim : Claim := LemmataLibrary.Carry.carry_swap\n"
        r = S.call_tool("verdict", "submit_verdict", {"challenge_id": self.b, "verdict": "PROVED", "proof": proof})  # fmt: skip
        self.assertTrue(r["accepted"], r)

    def test_4_freeze_with_import_and_comparator(self) -> None:
        digest = self.carry["sha256"]
        c = verdict_server._freeze(
            "library C", "∀ a b : ℕ, a + b + 1 = b + a + 1", "uses the Carry module", "",
            imports=["Mathlib", "LemmataLibrary.Carry"],
        )  # fmt: skip
        self.assertTrue(c["frozen"], c)
        frozen = verdict_server._challenge(c["challenge_id"])
        self.assertEqual(frozen["library"], {"LemmataLibrary.Carry": digest})
        plain = S.freeze_checked("library C plain", "∀ a b : ℕ, a + b + 1 = b + a + 1")
        self.assertNotEqual(plain, c["challenge_id"])  # the digest is part of the identity
        proof = "theorem claim : Claim := LemmataLibrary.Carry.carry_swap\n"
        r = S.call_tool("verdict", "submit_verdict", {"challenge_id": c["challenge_id"], "verdict": "PROVED", "proof": proof})  # fmt: skip
        self.assertTrue(r["accepted"], r)
        mixed = "namespace LemmataLibrary.Carry\ntheorem x : True := trivial\nend LemmataLibrary.Carry\n" + proof  # fmt: skip
        r = S.call_tool("verdict", "submit_verdict", {"challenge_id": c["challenge_id"], "verdict": "PROVED", "proof": mixed})  # fmt: skip
        self.assertIn("use the import", r["reason"])
        with self.assertRaisesRegex(lemma_library.LibraryError, "already imports"):
            lemma_library.use(c["challenge_id"], digest)


if __name__ == "__main__":
    unittest.main()
