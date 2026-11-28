"""Packed certificate-table artifacts (G.4): a content-addressed manifest written by
compute.certificate_table and read back, validated and turned into Lean by
lean.register_certificate. The model never relays the packed literals.

Store: STATE/artifacts/cert/<artifact>/ with manifest.json (canonical JSON: sorted keys,
compact separators, UTF-8, LF-free) and chunk_<i>.lean. `artifact` is the full SHA-256 of
the manifest bytes. A covering theorem built from it says only that `checker` holds on the
indexed rows; any link to a frozen claim needs its own Lean proof.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import stat
import uuid
from typing import Any

from . import board
from .common import STATE

CERT_DIR = STATE / "artifacts" / "cert"
MANIFEST_VERSION = 1
MAX_MANIFEST_BYTES = 64 << 20
MAX_CHUNK_FILE_BYTES = 16 << 20
MAX_ROWS = 10**6
ARTIFACT = re.compile(r"[0-9a-f]{64}")
LEAN_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
QUALIFIED = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
CHECKER_TYPES = {"ℕ → List ℕ → Bool", "Nat → List Nat → Bool"}
HEX = re.compile(r"0x[0-9a-fA-F]{16,}")


def canonical(manifest: dict[str, Any]) -> bytes:
    return json.dumps(manifest, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def rows_sha256(rows: list[list[int]]) -> str:
    return hashlib.sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()


def redact(text: str) -> str:
    """Error text without packed literals."""
    return HEX.sub("0x…", text)


def pack(part: list[list[int]], field_bits: list[int]) -> int:
    width, packed = sum(field_bits), 0
    offsets = [sum(field_bits[:i]) for i in range(len(field_bits))]
    for row in reversed(part):
        packed = (packed << width) | sum(v << off for v, off in zip(row, offsets, strict=True))
    return packed


def unpack(packed: int, count: int, field_bits: list[int]) -> list[list[int]]:
    width = sum(field_bits)
    rows = []
    for k in range(count):
        word, row = (packed >> (width * k)) & ((1 << width) - 1), []
        for bits in field_bits:
            row.append(word & ((1 << bits) - 1))
            word >>= bits
        rows.append(row)
    return rows


def checker_deps(problem: str, checker: str, use_lemmas: list[int]) -> list[dict[str, Any]]:
    """[{id, sha256}] of the dependency closure, after checking that `checker` is declared by
    one of those proved lemmas of `problem` with type ℕ → List ℕ → Bool."""
    if not QUALIFIED.fullmatch(checker):
        raise ValueError("checker must be a qualified Lean identifier")
    if not use_lemmas:
        raise ValueError("use_lemmas must include the lemma that defines the checker")
    db = board.connect()
    chain = board.lemma_chain(list(dict.fromkeys(use_lemmas)), db)
    deps = []
    for lemma_id in chain:
        row = board.lemma_row(lemma_id, db)
        if row["problem"] != problem or row["status"] != "proved" or not row["lean_source"]:
            raise ValueError(f"lemma {lemma_id} is not a proved lemma of {problem}")
        deps.append({"id": lemma_id, "sha256": board.sha256(row["lean_source"])})
    marks = ",".join("?" * len(chain))
    types = [
        r["type"]
        for r in db.execute(
            f"SELECT type FROM project_decls WHERE name = ? AND lemma_id IN ({marks})",
            (checker, *chain),
        )
    ]
    if not any(board.normalize_goal(t.split(" : ", 1)[-1]) in CHECKER_TYPES for t in types):
        raise ValueError(f"`{checker}` is not a checked ℕ → List ℕ → Bool of use_lemmas")
    return deps


def write(manifest: dict[str, Any], files: dict[str, str]) -> str:
    """Stage every file, then rename the directory into place. Returns the artifact id."""
    data = canonical(manifest)
    artifact = hashlib.sha256(data).hexdigest()
    final = CERT_DIR / artifact
    if final.is_dir() and not final.is_symlink():
        return artifact  # content-addressed: an existing directory has these exact bytes
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    staging = CERT_DIR / f".staging-{uuid.uuid4().hex}"
    staging.mkdir()
    try:
        for name, text in files.items():
            (staging / name).write_bytes(text.encode())
        (staging / "manifest.json").write_bytes(data)
        os.rename(staging, final)
    except OSError:
        shutil.rmtree(staging, ignore_errors=True)
        if not final.is_dir():
            raise
    return artifact


def _read_regular(path: os.PathLike | str, limit: int) -> bytes:
    """A regular file, never through a symlink, at most `limit` bytes."""
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode) or info.st_size > limit:
            raise ValueError(f"{os.path.basename(path)} is not a regular file within limits")
        with os.fdopen(fd, "rb", closefd=False) as f:
            return f.read(limit + 1)
    finally:
        os.close(fd)


def load(artifact: str) -> dict[str, Any]:
    """Validated manifest plus decoded chunk rows; raises ValueError(stage, reason)."""

    def fail(stage: str, reason: str, index: int | None = None):
        raise ArtifactError(stage, reason, index)

    if not isinstance(artifact, str) or not ARTIFACT.fullmatch(artifact):
        fail("artifact", "artifact must be 64 lowercase hex digits")
    directory = CERT_DIR / artifact
    try:
        info = os.lstat(directory)
    except FileNotFoundError:
        fail("artifact", "no such artifact")
    if not stat.S_ISDIR(info.st_mode):
        fail("artifact", "artifact directory is not a plain directory")
    try:
        data = _read_regular(directory / "manifest.json", MAX_MANIFEST_BYTES)
    except (OSError, ValueError) as e:
        fail("manifest", f"manifest unreadable: {type(e).__name__}")
    if hashlib.sha256(data).hexdigest() != artifact:
        fail("manifest", "manifest hash does not match the artifact id")
    try:
        m = json.loads(data)
    except json.JSONDecodeError:
        fail("manifest", "manifest is not JSON")
    if not isinstance(m, dict) or m.get("version") != MANIFEST_VERSION:
        fail("manifest", "unsupported manifest version")
    if canonical(m) != data:
        fail("manifest", "manifest is not canonical")
    bits = m.get("field_bits")
    if not (
        isinstance(bits, list)
        and bits
        and all(type(b) is int and 0 < b <= 4096 for b in bits)
        and isinstance(m.get("name"), str)
        and LEAN_NAME.fullmatch(m["name"])
        and type(m.get("chunk_rows")) is int
        and m["chunk_rows"] >= 1
        and type(m.get("total_rows")) is int
        and 0 < m["total_rows"] <= MAX_ROWS
        and (m.get("problem") is None or isinstance(m["problem"], str))
        and (
            m.get("checker") is None
            or (isinstance(m["checker"], str) and QUALIFIED.fullmatch(m["checker"]))
        )
        and isinstance(m.get("dependencies"), list)
        and isinstance(m.get("chunks"), list)
        and isinstance(m.get("rows_sha256"), str)
    ):
        fail("manifest", "manifest fields are missing or out of range")
    for dep in m["dependencies"]:
        if not (
            isinstance(dep, dict)
            and type(dep.get("id")) is int
            and isinstance(dep.get("sha256"), str)
            and re.fullmatch(r"[0-9a-f]{64}", dep["sha256"])
        ):
            fail("manifest", "malformed dependency entry")
    width = sum(bits)
    rows: list[list[int]] = []
    chunks = []
    base = 0
    for position, chunk in enumerate(m["chunks"]):
        if not isinstance(chunk, dict):
            fail("chunks", "malformed chunk entry", position)
        index, count, packed_hex = chunk.get("index"), chunk.get("count"), chunk.get("packed_hex")
        last = position == len(m["chunks"]) - 1
        if index != position or chunk.get("base") != base:
            fail("chunks", "chunks are not contiguous in index order", position)
        if type(count) is not int or not 0 < count <= m["chunk_rows"]:
            fail("chunks", "chunk row count out of range", position)
        if not last and count != m["chunk_rows"]:
            fail("chunks", "only the final chunk may be partial", position)
        if not isinstance(packed_hex, str) or not re.fullmatch(r"[0-9a-f]{1,}", packed_hex):
            fail("chunks", "packed value must be lowercase hex", position)
        if len(packed_hex) > (width * count + 3) // 4 + 1:
            fail("chunks", "packed value is wider than its rows", position)
        packed = int(packed_hex, 16)
        if packed >> (width * count):
            fail("chunks", "packed value has bits above its last row", position)
        try:
            file = _read_regular(directory / f"chunk_{index}.lean", MAX_CHUNK_FILE_BYTES)
        except (OSError, ValueError):
            fail("chunks", "chunk file missing or not a regular file", position)
        if hashlib.sha256(file).hexdigest() != chunk.get("file_sha256"):
            fail("chunks", "chunk file hash mismatch", position)
        part = unpack(packed, count, bits)
        rows += part
        chunks.append({"index": index, "base": base, "count": count, "packed_hex": packed_hex})
        base += count
    if base != m["total_rows"] or not chunks:
        fail("chunks", "chunk counts do not add up to total_rows")
    if rows_sha256(rows) != m["rows_sha256"]:
        fail("rows", "decoded rows do not match rows_sha256")
    return {**m, "chunks": chunks, "artifact": artifact}


class ArtifactError(ValueError):
    def __init__(self, stage: str, reason: str, index: int | None = None) -> None:
        super().__init__(reason)
        self.stage, self.reason, self.index = stage, reason, index

    def result(self) -> dict[str, Any]:
        out: dict[str, Any] = {"registered": False, "stage": self.stage, "reason": self.reason}
        if self.index is not None:
            out["index"] = self.index
        return out


def _table_header(name: str, field_bits: list[int]) -> str:
    """The decoder, the fuel-recursive checker and its soundness lemma for one row layout."""
    width = sum(field_bits)
    fields, offset = [], 0
    for bits in field_bits:
        fields.append(f"(r >>> {offset}) % 2 ^ {bits}" if offset else f"r % 2 ^ {bits}")
        offset += bits
    return f"""\
-- certificate_table `{name}`: fields {field_bits} bits, row k at bit {width} * k of a chunk.
def {name}Row (r : ℕ) : List ℕ := [{", ".join(fields)}]

/-- `{name}All chk n i t`: `chk` holds on rows 0..n-1 of `t`, row k with index `i + k`.
Recursion on the fuel `n` through `Nat.rec`, so the kernel reduces it directly. -/
noncomputable def {name}All (chk : ℕ → List ℕ → Bool) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih i t => chk i ({name}Row t) && ih (i + 1) (t >>> {width})) n

theorem {name}All_sound (chk : ℕ → List ℕ → Bool) (n : ℕ) :
    ∀ i t, {name}All chk n i t = true →
      ∀ k < n, chk (i + k) ({name}Row (t >>> ({width} * k))) = true := by
  induction n with
  | zero => intro i t _ k hk; omega
  | succ n ih =>
    intro i t h k hk
    have h' : chk i ({name}Row t) = true ∧ {name}All chk n (i + 1) (t >>> {width}) = true :=
      Bool.and_eq_true_iff.mp h
    rcases k with _ | k
    · simpa using h'.1
    · have := ih (i + 1) (t >>> {width}) h'.2 k (by omega)
      rwa [← Nat.shiftRight_add, show {width} + {width} * k = {width} * (k + 1) by ring,
        show i + 1 + k = i + (k + 1) by omega] at this
"""


def chunk_source(m: dict[str, Any], chunk: dict[str, Any]) -> str:
    """Server template for one chunk: the packed Nat, its length and the kernel check."""
    name, i = m["name"], chunk["index"]
    return (
        f"def {name}_{i} : ℕ := 0x{chunk['packed_hex']}\n"
        f"def {name}_{i}_len : ℕ := {chunk['count']}\n\n"
        f"theorem {name}_{i}_ok : {name}All {m['checker']} {name}_{i}_len {chunk['base']} "
        f"{name}_{i} = true := by decide +kernel\n"
    )


def cover_source(m: dict[str, Any]) -> str:
    """`rowAt k` picks chunk i for base_i ≤ k < base_i + count_i; the covering theorem says
    the checker holds at every index below total_rows (and nothing about any claim)."""
    name, chk, width, chunks = m["name"], m["checker"], sum(m["field_bits"]), m["chunks"]

    def row(c: dict[str, Any]) -> str:
        return f"{name}Row ({name}_{c['index']} >>> ({width} * (k - {c['base']})))"

    body = row(chunks[-1])
    for c in reversed(chunks[:-1]):
        body = f"if k < {c['base'] + c['count']} then {row(c)} else\n    {body}"
    lines = [
        f"def {name}_rowAt (k : ℕ) : List ℕ :=\n  {body}\n",
        f"theorem {name}_cover : ∀ k < {m['total_rows']}, {chk} k ({name}_rowAt k) = true := by",
        "  intro k hk",
        f"  unfold {name}_rowAt",
    ]
    if len(chunks) > 1:
        lines.append("  split_ifs")
    for c in chunks:
        i, b = c["index"], c["base"]
        bullet = "  · " if len(chunks) > 1 else "  "
        pad = "    " if len(chunks) > 1 else "  "
        lines += [
            f"{bullet}have h := {name}All_sound {chk} {name}_{i}_len {b} {name}_{i} {name}_{i}_ok"
            f" (k - {b}) (by unfold {name}_{i}_len; omega)",
            f"{pad}rwa [show {b} + (k - {b}) = k by omega] at h",
        ]
    return "\n".join(lines) + "\n"
