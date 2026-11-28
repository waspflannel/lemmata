"""Importable cross-problem lemma modules (I.11). Operator side.

  lemmas export PROBLEM --ids ID[,ID...] --module NAME   check and install LemmataLibrary.NAME
  lemmas list [--query TEXT]                             installed manifests
  lemmas use PROBLEM --sha256 DIGEST                     register the module body in PROBLEM

An export takes proved lemmas (their dependency closure), removes only the originating
challenge's leading prefix, wraps them in `namespace LemmataLibrary.NAME` and checks the
result as a standalone module on the pinned imports, without any challenge definitions: a
lemma about `Claim` or a challenge-only definition fails to elaborate and is refused. No
textual generalisation is attempted. The installed module is immutable and content-addressed
(STATE/lemma-library/<digest>/); a human module name maps to one digest per pin.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
import uuid
from pathlib import Path
from typing import Any

from . import board, verdict_server
from .common import PINS, SCRATCH, STANDARD_AXIOMS, STATE, WORK_PROJECT, run, sandboxed
from .common import scan_certificate as scan
from .common import sha256 as text_sha

LIBRARY = STATE / "lemma-library"
MODULE_NAME = re.compile(r"[A-Z][A-Za-z0-9_]{0,63}")
ALLOWED_IMPORTS = ("Mathlib",)


class LibraryError(Exception):
    pass


def pin() -> str:
    return f"{PINS['LEAN_TOOLCHAIN']}|mathlib={PINS['MATHLIB_REV']}"


def _canonical(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def digest_of(manifest: dict[str, Any], source: str) -> str:
    return hashlib.sha256(_canonical(manifest) + b"\n" + source.encode()).hexdigest()


def _lean_env() -> dict[str, str]:
    from .compute_server import _lean_env as env

    return env()


def check_module(source: str, names: list[str], timeout: float = 900) -> dict[str, Any]:
    """Elaborate `source` standalone (sandboxed one-shot lean on the work project's pins) and
    read every declaration's type and axioms."""
    probe = source + "\n" + "\n".join(f"#check @{n}\n#print axioms {n}" for n in names) + "\n"
    directory = SCRATCH / "lemma-library"
    directory.mkdir(parents=True, exist_ok=True)
    path = directory / f"M{uuid.uuid4().hex[:12]}.lean"
    path.write_text(probe, encoding="utf-8")
    env = _lean_env()
    try:
        cmd = sandboxed(
            [str(Path(env["LEAN_SYSROOT"]) / "bin" / "lean"), str(path)], env, [SCRATCH]
        )
        code, out, err = run(cmd, timeout=timeout, cwd=WORK_PROJECT, env=env)
    finally:
        path.unlink(missing_ok=True)
    text = out + err
    errors = [line for line in text.splitlines() if re.search(r":\d+:\d+: error", line)]
    types, axioms = {}, {}
    for name in names:
        if f"'{name}' does not depend on any axioms" in text:
            axioms[name] = []
        elif m := re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", text):
            axioms[name] = [a.strip() for a in m.group(1).split(",") if a.strip()]
        if m := re.search(rf"(?m)^{re.escape(name)} : (.*(?:\n[ \t]+.*)*)", text):
            types[name] = " ".join(m.group(1).split())
    return {"exit": code, "errors": errors[:5], "types": types, "axioms": axioms}


def _install(digest: str, module: str, source: str, manifest: dict[str, Any]) -> Path:
    final = LIBRARY / digest
    if final.is_dir():
        return final
    staging = LIBRARY / f".staging-{uuid.uuid4().hex}"
    rel = Path(*module.split(".")).with_suffix(".lean")
    (staging / rel).parent.mkdir(parents=True)
    (staging / rel).write_bytes(source.encode())
    (staging / "manifest.json").write_bytes(
        json.dumps(manifest, indent=1, ensure_ascii=False).encode() + b"\n"
    )
    os.rename(staging, final)
    return final


def _index() -> dict[str, Any]:
    path = LIBRARY / "index.json"
    return json.loads(path.read_text()) if path.exists() else {}


def _save_index(index: dict[str, Any]) -> None:
    LIBRARY.mkdir(parents=True, exist_ok=True)
    tmp = LIBRARY / f"index.json.{os.getpid()}.tmp"
    tmp.write_bytes(json.dumps(index, indent=1, sort_keys=True).encode() + b"\n")
    os.replace(tmp, LIBRARY / "index.json")


def export_module(problem: str, ids: list[int], name: str) -> dict[str, Any]:
    if not MODULE_NAME.fullmatch(name):
        raise LibraryError("module name must be one capitalised Lean identifier segment")
    c = verdict_server._challenge(problem)
    if [m for m in c["imports"] if m not in ALLOWED_IMPORTS]:
        raise LibraryError(
            f"unsupported imports {c['imports']}: exports build on {ALLOWED_IMPORTS}"
        )
    prefix = verdict_server._prefix(c)
    chain = board.lemma_chain(ids)
    bodies, sources = [], []
    for lemma_id in chain:
        row = board.lemma_row(lemma_id)
        if row["problem"] != problem or row["status"] != "proved" or not row["lean_source"]:
            raise LibraryError(f"lemma {lemma_id} is not a proved lemma of {problem}")
        body = board.strip_prefix(row["lean_source"], prefix).strip("\n")
        if reason := scan(body):
            raise LibraryError(f"lemma {lemma_id}: {reason}")
        bodies.append(body)
        sources.append({"lemma_id": lemma_id, "sha256": text_sha(body)})
    module = f"LemmataLibrary.{name}"
    body = f"namespace {module}\n\n" + "\n\n".join(bodies) + f"\n\nend {module}\n"
    source = "".join(f"import {m}\n" for m in c["imports"]) + "\n" + body
    from .lean_server import _decl_names

    names = _decl_names(body)
    if not names:
        raise LibraryError("nothing to export")
    result = check_module(source, names)
    if result["exit"] != 0 or result["errors"]:
        raise LibraryError("does not elaborate standalone (challenge definitions are not "
                           f"available to a library module): {result['errors'][:2]}")  # fmt: skip
    missing = [n for n in names if n not in result["axioms"] or n not in result["types"]]
    if missing:
        raise LibraryError(f"no type or axiom report for {missing[:5]}")
    bad = sorted({a for ax in result["axioms"].values() for a in ax} - set(STANDARD_AXIOMS))
    if bad:
        raise LibraryError(f"nonstandard axioms {bad}")
    manifest = {
        "module": module,
        "pin": pin(),
        "toolchain": PINS["LEAN_TOOLCHAIN"],
        "revs": {"mathlib": PINS["MATHLIB_REV"]},
        "imports": c["imports"],
        "sources": sources,
        "declarations": [{"name": n, "type": result["types"][n]} for n in names],
        "origin": problem,
    }
    digest = digest_of(manifest, source)
    index = _index()
    taken = index.get(pin(), {}).get(module)
    if taken and taken != digest:
        raise LibraryError(f"{module} is already {taken[:12]}… on this pin: choose a new name")
    path = _install(digest, module, source, {**manifest, "sha256": digest})
    index.setdefault(pin(), {})[module] = digest
    _save_index(index)
    return {
        "module": module,
        "sha256": digest,
        "pin": pin(),
        "decls": manifest["declarations"],
        "source_ids": [s["lemma_id"] for s in sources],
        "path": str(path / Path(*module.split(".")).with_suffix(".lean")),
    }


def load(digest: str) -> dict[str, Any]:
    """An installed module, re-verified against its digest; refuses a stale pin."""
    if not re.fullmatch(r"[0-9a-f]{64}", digest or ""):
        raise LibraryError("sha256 must be 64 lowercase hex digits")
    directory = LIBRARY / digest
    if directory.is_symlink() or not (directory / "manifest.json").is_file():
        raise LibraryError(f"no installed module {digest[:12]}…")
    manifest = json.loads((directory / "manifest.json").read_text(encoding="utf-8"))
    manifest.pop("sha256", None)
    rel = Path(*manifest["module"].split(".")).with_suffix(".lean")
    source = (directory / rel).read_text(encoding="utf-8")
    if digest_of(manifest, source) != digest:
        raise LibraryError("module files do not match their digest")
    if manifest["pin"] != pin():
        raise LibraryError(f"module was built for {manifest['pin']}, current pin is {pin()}")
    body = "\n".join(line for line in source.split("\n") if not line.startswith("import "))
    return {
        **manifest,
        "sha256": digest,
        "source": source,
        "body": body.strip("\n") + "\n",
        "path": str(directory / rel),
    }


def search(query: str | None) -> list[dict[str, Any]]:
    out = []
    for path in sorted(LIBRARY.glob("*/manifest.json")):
        m = json.loads(path.read_text(encoding="utf-8"))
        text = json.dumps(m, ensure_ascii=False).lower()
        if query and not all(w in text for w in query.lower().split()):
            continue
        out.append({
            "module": m["module"], "sha256": m["sha256"], "pin": m["pin"],
            "import": f"import {m['module']}", "declarations": m["declarations"],
            "current_pin": m["pin"] == pin(),
        })  # fmt: skip
    return out


def use(problem: str, digest: str) -> dict[str, Any]:
    """Register the module's import-free checked body as a proved lemma of `problem`."""
    from . import lean_server

    m = load(digest)
    c = verdict_server._challenge(problem)
    if m["module"] in c["imports"]:
        raise LibraryError(f"{problem} already imports {m['module']}: use the import, not a copy")
    name = f"library_{m['module'].rsplit('.', 1)[-1]}_{digest[:12]}"
    rows = (
        board.connect()
        .execute("SELECT id FROM lemmas WHERE problem = ? AND name = ?", (problem, name))
        .fetchall()
    )
    lemma_id = rows[0]["id"] if rows else board.add_lemma(
        problem, name, f"{m['module']} ({digest[:12]}…) from the lemma library", None, [], "lemma-library"  # noqa: E501
    )  # fmt: skip
    reg = lean_server.register_lemma(lemma_id, m["body"])
    if not reg.get("registered"):
        raise LibraryError(f"registration failed: {reg.get('reason')}")
    return {
        "challenge_id": problem,
        "module": m["module"],
        "sha256": digest,
        "lemma_id": lemma_id,
        "declarations": reg["declarations"],
    }


def materialize(directory: Path, library: dict[str, str]) -> None:
    """Copy the exact checked sources of `library` ({module: digest}) into a fresh Lake
    project (Challenge/Solution of a comparator run), as the `LemmataLibrary` lib."""
    for module, digest in sorted(library.items()):
        m = load(digest)
        if m["module"] != module:
            raise LibraryError(f"digest {digest[:12]}… is {m['module']}, not {module}")
        rel = Path(*module.split(".")).with_suffix(".lean")
        (directory / rel).parent.mkdir(parents=True, exist_ok=True)
        (directory / rel).write_bytes(m["source"].encode())


def main(argv: list[str]) -> None:
    parser = argparse.ArgumentParser(prog="lemmata-mcp lemmas", description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    e = commands.add_parser("export")
    e.add_argument("problem")
    e.add_argument("--ids", required=True)
    e.add_argument("--module", required=True)
    s = commands.add_parser("list")
    s.add_argument("--query")
    u = commands.add_parser("use")
    u.add_argument("problem")
    u.add_argument("--sha256", required=True)
    args = parser.parse_args(argv)
    sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[union-attr]
    try:
        if args.command == "export":
            ids = [int(x) for x in args.ids.split(",") if x.strip()]
            result: Any = export_module(args.problem, ids, args.module)
        elif args.command == "list":
            result = search(args.query)
        else:
            result = use(args.problem, args.sha256)
    except (LibraryError, ValueError) as e:
        print(json.dumps({"rejected": True, "reason": str(e)}, ensure_ascii=False))
        sys.exit(1)
    print(json.dumps(result, ensure_ascii=False))
