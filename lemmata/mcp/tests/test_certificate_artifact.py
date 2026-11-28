"""G.4: packed certificate tables registered server-side from content-addressed artifacts."""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import unittest

import _support as S

from lemmata_mcp import board, cert_artifact, verdict_server
from lemmata_mcp import compute_server as C
from lemmata_mcp import lean_server as L

GEN = "def rows():\n    for k in range(25):\n        yield (k, k * k % 7)\n"
BAD = "def rows():\n    for k in range(25):\n        yield (k, 0 if k == 13 else k * k % 7)\n"
HEXLIT = "0x"


def proved_count() -> int:
    q = "SELECT COUNT(*) FROM lemmas WHERE status = 'proved'"
    return board.connect().execute(q).fetchone()[0]


def manifest(artifact: str) -> dict:
    return json.loads((cert_artifact.CERT_DIR / artifact / "manifest.json").read_bytes())


def plant(m: dict, source: str) -> str:
    """A forged manifest written into the store under its own hash, with the chunk files of
    `source` (as an attacker with store access could)."""
    data = cert_artifact.canonical(m)
    digest = hashlib.sha256(data).hexdigest()
    target = cert_artifact.CERT_DIR / digest
    shutil.copytree(cert_artifact.CERT_DIR / source, target)
    (target / "manifest.json").write_bytes(data)
    return digest


class CertificateArtifact(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.cid = S.freeze_checked("certificate table", "∀ n : ℕ, n < 25 → n * n % 7 < 7")
        cls.false_cid = S.freeze_checked("certificate unrelated", "∀ n : ℕ, n < 5")
        reg = L.register_lemma(
            code="def sqchk (k : ℕ) (r : List ℕ) : Bool := r == [k, k * k % 7]",
            problem=cls.cid, name="sqchk", informal="row k is (k, k² mod 7)",
        )  # fmt: skip
        assert reg["registered"], reg
        cls.chk = reg["lemma_id"]

    @classmethod
    def tearDownClass(cls) -> None:
        S.stop_repl()

    def table(self, name: str, gen: str = GEN) -> dict:
        r = C.certificate_table(gen, [5, 3], chunk_rows=10, name=name, problem=self.cid,
                                checker="sqchk", use_lemmas=[self.chk])  # fmt: skip
        self.assertEqual(r["chunk_count"], 3)
        return r

    def test_1_three_chunks_register_and_cover(self) -> None:
        t = self.table("sq")
        self.assertNotIn(HEXLIT, json.dumps(t))
        self.assertNotIn("header", t)
        self.assertEqual([c["count"] for c in manifest(t["artifact"])["chunks"]], [10, 10, 5])
        before = proved_count()
        reg = L.register_certificate(t["artifact"])
        self.assertTrue(reg["registered"], reg)
        self.assertEqual(len(reg["chunk_ids"]), 3)
        self.assertEqual(proved_count(), before + 5)  # header, 3 chunks, cover
        self.assertNotIn(HEXLIT, json.dumps(reg))
        use = L.check(
            "theorem use_cover : sqchk 17 (sq_rowAt 17) = true := sq_cover 17 (by norm_num)",
            use_lemmas=[reg["cover_id"]],
        )
        self.assertTrue(use["ok"], use)
        again = L.register_certificate(t["artifact"])  # deterministic retry
        self.assertEqual((again["cover_id"], again["chunk_ids"]), (reg["cover_id"], reg["chunk_ids"]))  # fmt: skip
        self.assertEqual(proved_count(), before + 5)
        self.__class__.cover = reg["cover_id"]
        self.__class__.good = t["artifact"]

    def test_2_false_middle_row_registers_nothing(self) -> None:
        t = self.table("sqbad", BAD)
        before = proved_count()
        reg = L.register_certificate(t["artifact"])
        self.assertFalse(reg["registered"])
        self.assertEqual((reg["stage"], reg.get("index")), ("chunk", 1))
        self.assertNotRegex(reg["reason"], r"0x[0-9a-f]{16}")
        self.assertEqual(proved_count(), before)

    def test_3_forged_and_unsafe_artifacts(self) -> None:
        t = self.table("sqf")
        good, m = t["artifact"], manifest(t["artifact"])
        before = proved_count()
        cases = {}
        truncated = {**m, "chunks": m["chunks"][:2]}
        cases["truncated"] = plant(truncated, good)
        swapped = {**m, "chunks": [m["chunks"][1], m["chunks"][0], m["chunks"][2]]}
        cases["reordered"] = plant(swapped, good)
        cases["wrong problem"] = plant({**m, "problem": self.false_cid}, good)
        high = [dict(c) for c in m["chunks"]]
        high[2]["packed_hex"] = format(int(high[2]["packed_hex"], 16) | (1 << 41), "x")
        cases["high bits"] = plant({**m, "chunks": high}, good)
        flip = [dict(c) for c in m["chunks"]]
        flip[1]["packed_hex"] = format(int(flip[1]["packed_hex"], 16) ^ 1, "x")
        cases["rows digest"] = plant({**m, "chunks": flip}, good)
        stages = {k: L.register_certificate(v) for k, v in cases.items()}
        self.assertIn("do not add up", stages["truncated"]["reason"])
        self.assertIn("contiguous", stages["reordered"]["reason"])
        self.assertEqual(stages["wrong problem"]["stage"], "dependencies")
        self.assertIn("bits above", stages["high bits"]["reason"])
        self.assertIn("rows_sha256", stages["rows digest"]["reason"])
        # Forged header text in a chunk file: its hash no longer matches.
        forged = self.table("sqh")["artifact"]
        path = cert_artifact.CERT_DIR / forged / "chunk_0.lean"
        path.write_text(path.read_text().replace("theorem sqhAll_sound", "axiom sqhAll_sound"))
        stages["header"] = L.register_certificate(forged)
        self.assertIn("chunk file hash mismatch", stages["header"]["reason"])
        stages["traversal"] = L.register_certificate("../../state/whiteboard.db")
        self.assertEqual(stages["traversal"]["stage"], "artifact")
        link = cert_artifact.CERT_DIR / ("e" * 64)
        os.symlink(cert_artifact.CERT_DIR / good, link)
        stages["symlink"] = L.register_certificate("e" * 64)
        self.assertIn("not a plain directory", stages["symlink"]["reason"])
        inner = cert_artifact.CERT_DIR / ("d" * 64)
        inner.mkdir()
        os.symlink(cert_artifact.CERT_DIR / good / "manifest.json", inner / "manifest.json")
        stages["manifest symlink"] = L.register_certificate("d" * 64)
        self.assertIn("unreadable", stages["manifest symlink"]["reason"])
        shutil.copytree(cert_artifact.CERT_DIR / good, cert_artifact.CERT_DIR / ("f" * 64))
        stages["hash"] = L.register_certificate("f" * 64)
        self.assertIn("hash does not match", stages["hash"]["reason"])
        for name, r in stages.items():
            self.assertFalse(r["registered"], name)
            self.assertNotIn(HEXLIT, json.dumps(r), name)
        self.assertEqual(proved_count(), before)

    def test_4_crash_before_commit(self) -> None:
        t = self.table("sqc")
        before = proved_count()
        original, calls = board.record_proved_lemma, []

        def crash(*args, **kw):
            calls.append(1)
            if len(calls) == 3:
                raise RuntimeError("simulated crash")
            return original(*args, **kw)

        board.record_proved_lemma = crash
        try:
            with self.assertRaisesRegex(RuntimeError, "simulated crash"):
                L.register_certificate(t["artifact"])
        finally:
            board.record_proved_lemma = original
        self.assertEqual(proved_count(), before)
        rows = board.connect().execute("SELECT 1 FROM lemmas WHERE name LIKE 'sqc\\_%' ESCAPE '\\'")
        self.assertIsNone(rows.fetchone())
        self.assertTrue(L.register_certificate(t["artifact"])["registered"])

    def test_5_stdio_payloads_and_unrelated_verdict(self) -> None:
        S.stop_repl()
        t = S.call_tool("compute", "certificate_table", {
            "generator": GEN, "field_bits": [5, 3], "chunk_rows": 10, "name": "sqs",
            "problem": self.cid, "checker": "sqchk", "use_lemmas": [self.chk]})  # fmt: skip
        self.assertNotIn(HEXLIT, json.dumps(t))
        retry = S.call_tool("lean", "register_certificate", {"artifact": self.good})
        self.assertTrue(retry["registered"] and retry["existing"], retry)
        self.assertNotIn(HEXLIT, json.dumps(retry))
        # The covering theorem says nothing about an unrelated universal claim.
        prefix = verdict_server._prefix(verdict_server._challenge(self.cid))
        body = board.lemma_sources(board.lemma_chain([self.cover]), prefix)
        proof = body + "\n\ntheorem claim : Claim := by\n  unfold Claim\n  intro n\n  have := sq_cover n\n  omega\n"  # fmt: skip
        r = S.call_tool("verdict", "submit_verdict", {"challenge_id": self.false_cid, "verdict": "PROVED", "proof": proof})  # fmt: skip
        self.assertFalse(r["accepted"], r)
        self.assertIn("comparator rejected", r["reason"])


if __name__ == "__main__":
    unittest.main()
