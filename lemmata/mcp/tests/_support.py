"""Shared test setup: a temporary LEMMATA_HOME whose toolchains are the installed ones
(symlinked) and whose state, scratch and run files are fresh. Import this before lemmata_mcp:
lemmata_mcp.common reads LEMMATA_HOME at import time."""

from __future__ import annotations

import atexit
import json
import os
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REAL = Path(os.environ.get("LEMMATA_REAL_HOME", Path.home() / ".lemmata"))
REPO = Path(__file__).resolve().parents[3]  # the checkout root (…/lemmata/mcp/tests)
RUN = Path(os.environ.get("LEMMATA_RUN", "/mnt/c/Users/jaden/lemmata-run"))
LINKED = (
    "lean", "verify", "miniforge3", "formal-conjectures", "pi-base", "loogle", "kimina-venv",
    "m2", "venv", "graphs", "options.env", "src",
)  # fmt: skip
# Directories whose files are linked one by one, so a test can add or replace files there
# (a rebuilt index, a fixture b-file, the test's own lemmata-mcp) without touching REAL.
PER_FILE = {"bin": ("lemmata-mcp",), "index": ("decls.jsonl",), "oeis": ()}

HOME = Path(tempfile.mkdtemp(prefix="lemmata-test-"))
for name in LINKED:
    if (REAL / name).exists():
        (HOME / name).symlink_to(REAL / name)
for name, skip in PER_FILE.items():
    (HOME / name).mkdir()
    for entry in (REAL / name).iterdir() if (REAL / name).is_dir() else ():
        if entry.name not in skip and entry.is_file():
            (HOME / name / entry.name).symlink_to(entry)
(HOME / "oeis" / "bfiles").mkdir()
(HOME / "bin" / "lemmata-mcp").write_text(
    "#!/bin/sh\n"
    f'export PATH="{HOME}/bin:{Path.home()}/.elan/bin:/usr/local/bin:/usr/bin:/bin"\n'
    f'export LEMMATA_HOME="{HOME}"\n'
    f'exec "{sys.executable}" -m lemmata_mcp "$@"\n'
)
(HOME / "bin" / "lemmata-mcp").chmod(0o755)
(HOME / "state").mkdir()
(HOME / "scratch").mkdir()
if (REAL / "state" / "learn-vendor").exists():  # offline Learn pages
    (HOME / "state" / "learn-vendor").symlink_to(REAL / "state" / "learn-vendor")
os.environ["LEMMATA_HOME"] = str(HOME)
if os.environ.get("LEMMATA_KEEP_TEST_HOME") != "1":
    atexit.register(shutil.rmtree, HOME, True)

ENV = {**os.environ, "LEMMATA_HOME": str(HOME), "PYTHONUTF8": "1"}


def cli(*args: str, check: bool = True, timeout: float = 600, env: dict | None = None):
    """Run `lemmata-mcp ARGS` (the installed entry point's module) against the test home."""
    proc = subprocess.run(
        [sys.executable, "-m", "lemmata_mcp", *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=timeout,
        env={**ENV, **(env or {})},
    )
    if check and proc.returncode != 0:
        raise AssertionError(f"lemmata-mcp {' '.join(args)} failed:\n{proc.stdout}\n{proc.stderr}")
    return proc


def cli_json(*args: str, **kw) -> dict:
    out = cli(*args, **kw).stdout.strip().splitlines()
    return json.loads(out[-1])


def call_tools(server: str, calls: list[tuple[str, dict]], timeout: float = 3600) -> list:
    """Call tools of one MCP server over stdio (one server process for all calls). Each
    result is the decoded structured content, or {"_error": text} for a tool error."""
    import asyncio

    from mcp import ClientSession
    from mcp.client.stdio import StdioServerParameters, stdio_client

    async def go() -> list:
        params = StdioServerParameters(
            command=sys.executable, args=["-m", "lemmata_mcp", server], env=ENV
        )
        out = []
        async with stdio_client(params) as (read, write), ClientSession(read, write) as session:
            await session.initialize()
            for tool, args in calls:
                r = await asyncio.wait_for(session.call_tool(tool, args), timeout)
                text = " ".join(getattr(c, "text", "") for c in r.content)
                if r.is_error:
                    out.append({"_error": text})
                    continue
                sc = r.structured_content
                if isinstance(sc, dict) and set(sc) == {"result"}:
                    sc = sc["result"]
                out.append(sc if sc is not None else json.loads(text))
        return out

    return asyncio.run(go())


def call_tool(server: str, tool: str, args: dict, timeout: float = 3600):
    return call_tools(server, [(tool, args)], timeout)[0]


def copy_db(src: Path, dst: Path) -> None:
    """Consistent copy of a live SQLite database (backup API)."""
    dst.parent.mkdir(parents=True, exist_ok=True)
    with sqlite3.connect(f"file:{src}?mode=ro", uri=True) as a, sqlite3.connect(dst) as b:
        a.backup(b)


def copy_real_state() -> None:
    """The installed verdict and whiteboard databases, copied: historical rows, isolated."""
    for name in ("verdicts.db", "whiteboard.db"):
        copy_db(REAL / "state" / name, HOME / "state" / name)


def freeze_fixture(
    title: str,
    claim: str,
    preamble: str = "",
    predicate: str | None = None,
    variables: list | None = None,
) -> str:
    """Insert a challenge row directly (no Lean elaboration): for tests that never send its
    text to Lean or comparator. Tests that need a checked challenge use verdict._freeze."""
    from lemmata_mcp import verdict_server
    from lemmata_mcp.common import sha256

    canonical = json.dumps(
        {
            "imports": ["Mathlib"],
            "preamble": preamble,
            "claim": claim,
            "predicate": predicate,
            "variables": variables,
            "second_of": None,
        },
        sort_keys=True,
    )
    cid = sha256(canonical)[:16]
    db = verdict_server.connect()
    db.execute(
        "INSERT OR IGNORE INTO challenges (id, title, informal, imports, preamble, claim,"
        " predicate, variables, require_equivalence, second_of, created_at)"
        " VALUES (?, ?, ?, ?, ?, ?, ?, ?, 0, NULL, ?)",
        (
            cid,
            title,
            title,
            json.dumps(["Mathlib"]),
            preamble,
            claim,
            predicate,
            json.dumps(variables) if variables else None,
            time.time(),
        ),
    )
    db.close()
    return cid


def freeze_checked(title: str, claim: str, preamble: str = "", **kw) -> str:
    """A challenge frozen the real way (Challenge.lean elaborated) in the test home."""
    from lemmata_mcp import verdict_server

    result = verdict_server._freeze(title, claim, title, preamble, **kw)
    assert result["frozen"], result
    return result["challenge_id"]


def stop_repl() -> None:
    """Free the in-process REPL (about 7 GB) before a server subprocess starts its own."""
    import lemmata_mcp.lean_server as lean

    lean.repl._kill()


def windows_temp() -> Path | None:
    """A fresh Windows-side temp directory as a WSL path, or None outside WSL."""
    if not shutil.which("powershell.exe"):
        return None
    win = subprocess.run(
        ["powershell.exe", "-NoProfile", "-Command", "[IO.Path]::GetTempPath()"],
        capture_output=True,
        text=True,
        stdin=subprocess.DEVNULL,
    ).stdout.strip()
    base = Path(
        subprocess.run(["wslpath", "-u", win], capture_output=True, text=True).stdout.strip()
    )
    return Path(tempfile.mkdtemp(prefix="lemmata-test-", dir=base))


def to_windows(path: Path) -> str:
    return subprocess.run(
        ["wslpath", "-w", str(path)], capture_output=True, text=True
    ).stdout.strip()
