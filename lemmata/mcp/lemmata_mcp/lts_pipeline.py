"""Operator pipeline from an accepted harness proof to a Left to Solve pull request (H.3).

  lemmata-mcp lts port ID [--oma DIR] [--submission N] [--skeleton FILE] [--adapter FILE]
  lemmata-mcp lts check ID [--oma DIR] [--fc DIR] [--confirm-drift REASON]
  lemmata-mcp lts submit ID [--oma DIR] [--approve-pr PORT_SHA256] [--wait-for-approval]

Each prints one JSON object. `port` and `check` work in a private clone of the OMA base under
STATE/lts/<ID>/oma (the operator's checkout, branch and proofs are never touched) and never
acquire a lease. `check` runs OMA's own tools/lint.py and tools/check.sh under the catalog's
formal-conjectures pin. A passed LTS check is not a harness verdict and changes none.
`submit` is operator-only: without `--approve-pr` it stops at `ready_for_approval`; only the
approved port digest, passed explicitly on the command line, lets it push and open the pull
request. Nothing (environment, campaign, retry) can stand in for that approval.

Journal: STATE/lts/<ID>/state.json, replaced atomically under an exclusive per-ID lock, and
reconciled with the real file, commit, remote ref and pull request on every run.
"""

from __future__ import annotations

import argparse
import contextlib
import fcntl
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Any

from . import board, verdict_server
from .common import STATE

LTS_DIR = STATE / "lts"
SCHEMA = 1
BEAT_SECONDS = 300
CHECK_TIMEOUT = 3600
TOKENS = ("GH_TOKEN", "GITHUB_TOKEN", "GH_ENTERPRISE_TOKEN", "GITHUB_ENTERPRISE_TOKEN")
ATTRIBUTION = "-- Proof found by the lemmata harness and checked by its comparator; ported for OMA."
DEFAULT_UPSTREAM = "GuillaumeBAUD-coder/open-math-agents"


class PipelineError(Exception):
    def __init__(self, reason: str, **fields: Any) -> None:
        super().__init__(reason)
        self.fields = {"reason": reason, **fields}


def _sha(data: bytes | str) -> str:
    return hashlib.sha256(data.encode() if isinstance(data, str) else data).hexdigest()


def _slug(problem_id: str) -> str:
    return re.sub(r"[^A-Za-z0-9._-]", "_", problem_id)


def _branch(problem_id: str) -> str:
    """The branch name tools/oma.sh submit would use."""
    return "oma/" + re.sub(r"[^A-Za-z0-9._-]", "-", problem_id)[:80]


def _clean_env(**extra: str) -> dict[str, str]:
    """No GitHub credentials for anything but the explicit publication steps."""
    env = {k: v for k, v in os.environ.items() if k not in TOKENS}
    return {**env, **extra}


def _run(
    cmd: list[str], cwd: Path, env: dict | None = None, timeout: float = 600
) -> subprocess.CompletedProcess:
    """Run to completion; on timeout kill the whole process group (lake, lean) and raise
    TimeoutExpired, so a deadline leaves no checker running."""
    proc = subprocess.Popen(
        cmd,
        cwd=cwd,
        env=env or _clean_env(),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        stdin=subprocess.DEVNULL,
        text=True,
        start_new_session=True,
    )
    try:
        out, err = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        proc.communicate()
        raise
    return subprocess.CompletedProcess(cmd, proc.returncode, out, err)


def _git(cwd: Path, *args: str, env: dict | None = None, check: bool = True) -> str:
    proc = _run(["git", *args], cwd, env)
    if check and proc.returncode != 0:
        raise PipelineError(f"git {' '.join(args[:2])} failed: {proc.stderr.strip()[-500:]}")
    return proc.stdout.strip()


# --- journal ----------------------------------------------------------------------------------


def _dir(problem_id: str) -> Path:
    path = LTS_DIR / _slug(problem_id)
    path.mkdir(parents=True, exist_ok=True)
    return path


@contextlib.contextmanager
def _locked(path: Path, what: str):
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "a") as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise PipelineError(f"another lts job holds {what}") from None
        try:
            yield
        finally:
            fcntl.flock(handle, fcntl.LOCK_UN)


def load(problem_id: str) -> dict[str, Any]:
    path = _dir(problem_id) / "state.json"
    if not path.exists():
        return {"schema": SCHEMA, "problem_id": problem_id, "attempts": 0, "checks": []}
    return json.loads(path.read_text(encoding="utf-8"))


def save(problem_id: str, state: dict[str, Any]) -> None:
    path = _dir(problem_id) / "state.json"
    tmp = path.with_name(f"state.json.{os.getpid()}.tmp")
    tmp.write_bytes((json.dumps(state, indent=1, ensure_ascii=False) + "\n").encode())
    os.replace(tmp, path)


# --- inputs -------------------------------------------------------------------------------------


def select_submission(problem_id: str, submission: int | None) -> dict[str, Any]:
    """The accepted, comparator-backed proof for the challenge frozen from `problem_id`."""
    db = verdict_server.connect()
    challenges = [
        r["challenge_id"]
        for r in db.execute(
            "SELECT challenge_id FROM left_to_solve_briefs WHERE problem_id = ?", (problem_id,)
        )
    ]
    if not challenges:
        raise PipelineError(f"no challenge was frozen from Left to Solve {problem_id}")
    marks = ",".join("?" * len(challenges))
    rows = [
        dict(r)
        for r in db.execute(
            f"SELECT * FROM submissions WHERE challenge_id IN ({marks}) AND accepted = 1"
            " AND verdict IN ('PROVED', 'DISPROVED') ORDER BY id",
            challenges,
        )
    ]
    for cid in challenges:
        verdicts = {r["verdict"] for r in rows if r["challenge_id"] == cid}
        if len(verdicts) > 1:
            raise PipelineError(f"challenge {cid} has conflicting accepted verdicts: escalate")
    if submission is not None:
        rows = [r for r in rows if r["id"] == submission]
        if not rows:
            raise PipelineError(
                f"submission {submission} is not an accepted verdict of {problem_id}"
            )
    with_proof = [r for r in rows if json.loads(r["certificate"]).get("proof")]
    if not with_proof:
        if rows:
            raise PipelineError(
                "only a replay-only DISPROVED exists: there is no Lean proof to port"
            )
        raise PipelineError(f"no accepted PROVED/DISPROVED proof for {problem_id}")
    if submission is None and len({r["challenge_id"] for r in with_proof}) > 1:
        raise PipelineError("several challenges map to this problem: pass --submission")
    row = with_proof[-1]
    c = verdict_server._challenge(row["challenge_id"])
    return {
        "challenge_id": row["challenge_id"],
        "submission_id": row["id"],
        "verdict": row["verdict"],
        "proof": json.loads(row["certificate"])["proof"],
        "challenge": c,
        "prefix": verdict_server._prefix(c),
    }


def catalog_entry(oma: Path, problem_id: str) -> tuple[dict[str, Any], dict[str, Any]]:
    cat = json.loads((oma / "data" / "catalog.json").read_text(encoding="utf-8"))
    entry = next((p for p in cat["problems"] if p["id"] == problem_id), None)
    if entry is None:
        raise PipelineError(f"{problem_id} is not in the OMA catalog")
    return entry, cat["meta"]


def _skeleton_from_brief(text: str) -> str | None:
    match = re.search(r"== YOUR FILE =+\n(.*?)\n(?:To refute instead:|== )", text, re.S)
    return match.group(1).strip("\n") + "\n" if match else None


def resolve_skeleton(oma: Path, problem_id: str, given: Path | None) -> tuple[str, str]:
    """The immutable skeleton: a supplied file, the held local skeleton, or the one the desk
    returned to the OMA client (its agent brief). Never an already-proved file."""
    if given is not None:
        return given.read_text(encoding="utf-8"), str(given)
    held = oma / "proofs" / f"{problem_id}.lean"
    if held.exists() and re.search(r":=\s*by\s+sorry\s*$", held.read_text(encoding="utf-8")):
        return held.read_text(encoding="utf-8"), str(held)
    brief = oma / ".oma" / "briefs" / f"{problem_id}.txt"
    if brief.exists() and (text := _skeleton_from_brief(brief.read_text(encoding="utf-8"))):
        return text, str(brief)
    raise PipelineError("no skeleton: pass --skeleton (the file tools/oma.sh next wrote)")


def target_line(entry: dict[str, Any], polarity: str) -> str:
    if polarity == "proof":
        return f"theorem OMA.solution : type_of% @{entry['decl']} :="
    return f"theorem OMA.disproof : ¬ (type_of% @{entry['decl']}) :="


def check_skeleton(skeleton: str, entry: dict[str, Any]) -> list[str]:
    lines = skeleton.split("\n")
    if lines[0].strip() != f"import {entry['module']}":
        raise PipelineError(f"skeleton must start with `import {entry['module']}`")
    want = target_line(entry, "proof")
    index = next((i for i, line in enumerate(lines) if line.startswith(want)), None)
    if index is None or "sorry" not in "\n".join(lines[index:]):
        raise PipelineError(f"skeleton has no placeholder `{want} by sorry` for {entry['decl']}")
    return lines[:index]


# --- Lean structure -------------------------------------------------------------------------

COMMAND = re.compile(
    r"^(?:@\[[^\]\n]*\][ \t]*\n?)?(?:(?:private|protected|noncomputable|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|namespace|end|section|open"
    r"|example|set_option|variable|universe)\b",
    re.M,
)


def mask(text: str) -> str:
    """`text` with comments (nested) and string literals blanked, offsets kept."""
    out, i, n, depth = list(text), 0, len(text), 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out[i:j] = " " * (j - i)
            i = j
        elif text.startswith("/-", i):
            depth += 1
            out[i : i + 2] = "  "
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out[i : i + 2] = "  "
            i += 2
        elif depth:
            out[i] = out[i] if text[i] == "\n" else " "
            i += 1
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"' and text[j] != "\n":
                j += 2 if text[j] == "\\" else 1
            out[i + 1 : j] = " " * (j - i - 1)
            i = j + 1
        else:
            i += 1
    return "".join(out)


def _strip_parens(rhs: str) -> str:
    body = rhs.strip()
    if body.startswith("(") and body.endswith(")"):
        depth = 0
        for k, char in enumerate(mask(body)):
            depth += char == "("
            depth -= char == ")"
            if depth == 0 and k < len(body) - 1:
                return body  # the first paren closes early: not one wrapping pair
        return body[1:-1].strip("\n")
    return body


def transplant(proof: str, prefix: str, polarity: str) -> dict[str, Any]:
    """Split a certificate into helper declarations and the proof term of the claim (for a
    goal-tree certificate: the root lemma's body). Raises PipelineError(needs_adapter=True)
    on any structure it does not recognise."""
    head, text = board.split_prefix(proof, prefix)
    blank = mask(text)
    name = "claim" if polarity == "proof" else "claim_neg"
    finals = list(
        re.finditer(
            rf"^theorem\s+{name}\s*:\s*{'¬\\s*' if name == 'claim_neg' else ''}Claim\s*:=",
            blank,
            re.M,
        )
    )
    if not finals:
        raise PipelineError(f"no top-level `theorem {name}`", needs_adapter=True)
    final = finals[-1]
    if COMMAND.search(blank, final.end()):
        raise PipelineError(f"declarations follow `theorem {name}`", needs_adapter=True)
    rhs, helpers = text[final.end() :].strip(), text[: final.start()]
    root = None
    if re.fullmatch(r"[A-Za-z_][\w'.]*", rhs):
        hb = mask(helpers)
        statement = r"¬\s*\(?\s*Claim\s*\)?" if polarity == "disproof" else r"\(?\s*Claim\s*\)?"
        found = list(re.finditer(rf"^theorem\s+{re.escape(rhs)}\s*:\s*{statement}\s*:=", hb, re.M))
        if not found:
            raise PipelineError(f"root declaration `{rhs}` not found", needs_adapter=True)
        start = found[-1]
        after = COMMAND.search(hb, start.end())
        end = after.start() if after else len(helpers)
        root = rhs
        rhs = _strip_parens(helpers[start.end() : end])
        helpers = helpers[: start.start()] + helpers[end:]
    uses_claim = bool(
        re.search(r"(?<![\w.'])(Claim|lemmataLtsTarget)(?![\w'])", mask(helpers + "\n" + rhs))
    )
    return {
        "helpers": helpers.strip("\n"),
        "rhs": rhs,
        "root": root,
        "pasted_prefix": bool(head),
        "uses_claim": uses_claim,
    }


def claim_helper(c: dict[str, Any]) -> str:
    """A local copy of the frozen claim (`lemmataLtsTarget` and `Claim`) for helpers that
    mention it; `set_option` lines (refused by OMA's lint) are dropped."""
    preamble = c["preamble"]
    match = re.search(
        r"(?ms)^(?:(?:open [^\n]* in|set_option [^\n]* in)\n)*"
        r"noncomputable def lemmataLtsTarget\b.*?\n\)",
        preamble,
    )
    if match is None:
        raise PipelineError("cannot locate the frozen target definition", needs_adapter=True)
    block = "\n".join(
        line for line in match.group(0).split("\n") if not line.startswith("set_option ")
    )
    namespace, _, _ = c["claim"].strip().rpartition(".")
    opens = [line for line in preamble.split("\n") if re.match(r"open [\w. ]+$", line)]
    body = "\n".join([*opens, "", block])
    if namespace:
        body = f"namespace {namespace}\n{body}\nend {namespace}"
    return f"{body}\n\ndef Claim : Prop := {c['claim'].strip()}\n"


def build_port(skeleton: str, entry: dict[str, Any], sel: dict[str, Any]) -> tuple[str, dict]:
    header = check_skeleton(skeleton, entry)
    polarity = "proof" if sel["verdict"] == "PROVED" else "disproof"
    parts = transplant(sel["proof"], sel["prefix"], polarity)
    pieces = ["\n".join(header).rstrip("\n"), ATTRIBUTION, ""]
    for module, digest in sorted((sel["challenge"].get("library") or {}).items()):
        # OMA has no LemmataLibrary module: expand its exact checked source (I.11).
        from .lemma_library import load

        pieces += [
            f"-- {module} ({digest[:12]}…) from the lemmata lemma library",
            load(digest)["body"],
        ]
    if parts["uses_claim"]:
        pieces += [claim_helper(sel["challenge"])]
    if parts["helpers"]:
        pieces += [parts["helpers"], ""]
    pieces.append(f"{target_line(entry, polarity)} {parts['rhs'].strip()}\n")
    return "\n".join(pieces), {**parts, "polarity": polarity}


# --- OMA side -------------------------------------------------------------------------------


def _upstream_repo(oma: Path) -> str:
    try:
        text = (oma / "tools" / "oma.sh").read_text(encoding="utf-8")
        match = re.search(r'^UPSTREAM_REPO="([\w.-]+/[\w.-]+)"', text, re.M)
        return match.group(1) if match else DEFAULT_UPSTREAM
    except OSError:
        return DEFAULT_UPSTREAM


def _worktree(problem_id: str, oma: Path, base: str) -> Path:
    """A private clone of the OMA base, detached at `base`."""
    work = _dir(problem_id) / "oma"
    if not (work / ".git").exists():
        shutil.rmtree(work, ignore_errors=True)
        _git(_dir(problem_id), "clone", "--quiet", "--shared", "--no-checkout", str(oma), str(work))
    _git(work, "fetch", "--quiet", str(oma), base)
    _git(work, "checkout", "--quiet", "--detach", "--force", base)
    return work


def lint(work: Path, problem_id: str) -> dict[str, Any]:
    proc = _run(
        ["python3", "-I", "tools/lint.py", f"proofs/{problem_id}.lean", "data/catalog.json"], work
    )
    try:
        out = json.loads(proc.stdout.strip().splitlines()[-1])
    except (json.JSONDecodeError, IndexError):
        out = {"ok": False, "errors": [f"lint produced no JSON: {proc.stderr.strip()[-300:]}"]}
    out["exit"] = proc.returncode
    return out


def _lint_ok(result: dict[str, Any], problem_id: str, polarity: str) -> bool:
    theorem = "OMA.solution" if polarity == "proof" else "OMA.disproof"
    return (
        result.get("exit") == 0
        and result.get("ok") is True
        and result.get("problem") == problem_id
        and result.get("theorem") == theorem
        and result.get("type") == "proof"
    )


class Heartbeat:
    """tools/oma.sh beat for a lease the operator already holds (never acquires one): once now,
    then every BEAT_SECONDS until stopped. A STOP (settled or released) suppresses
    publication."""

    def __init__(self, oma: Path, problem_id: str, interval: float = BEAT_SECONDS) -> None:
        self.oma, self.problem_id, self.interval = oma, problem_id, interval
        self.held = (oma / ".oma" / "leases" / problem_id).exists()
        self.beats, self.errors, self.stopped, self.last = 0, [], False, None
        self._halt = threading.Event()
        self._thread: threading.Thread | None = None

    def beat(self) -> None:
        if not self.held or self.stopped:
            return
        try:
            proc = _run(["bash", "tools/oma.sh", "beat", self.problem_id], self.oma, timeout=90)
        except subprocess.TimeoutExpired:
            self.errors.append("beat timed out (transient)")
            return
        self.last = time.time()
        if proc.returncode == 0:
            self.beats += 1
        elif proc.returncode == 3:
            self.stopped = True
            self.errors.append("lease lost: " + proc.stdout.strip()[-200:])
        else:
            self.errors.append(f"beat failed (transient): {proc.stderr.strip()[-200:]}")

    def __enter__(self) -> Heartbeat:
        self.beat()
        if self.held:
            self._thread = threading.Thread(target=self._loop, daemon=True)
            self._thread.start()
        return self

    def _loop(self) -> None:
        while not self._halt.wait(self.interval):
            self.beat()

    def __exit__(self, *exc: Any) -> None:
        self._halt.set()
        if self._thread:
            self._thread.join(timeout=5)

    def status(self) -> dict[str, Any]:
        return {
            "lease_held": self.held,
            "beats": self.beats,
            "stopped": self.stopped,
            "errors": self.errors[-3:],
            "next_beat_s": self.interval if self.held and not self.stopped else None,
        }


# --- commands -------------------------------------------------------------------------------


def port(args: argparse.Namespace) -> dict[str, Any]:
    oma = Path(args.oma).expanduser()
    with _locked(_dir(args.id) / "lock", args.id):
        state = load(args.id)
        sel = select_submission(args.id, args.submission)
        entry, _ = catalog_entry(oma, args.id)
        skeleton, skeleton_source = resolve_skeleton(oma, args.id, args.skeleton)
        base = _git(oma, "rev-parse", "HEAD")
        work = _worktree(args.id, oma, base)
        proof_sha = _sha(sel["proof"])
        result: dict[str, Any] = {
            "problem_id": args.id,
            "challenge_id": sel["challenge_id"],
            "submission_id": sel["submission_id"],
            "proof_sha256": proof_sha,
            "skeleton_sha256": _sha(skeleton),
            "file": f"proofs/{args.id}.lean",
            "reason": None,
        }
        target = work / "proofs" / f"{args.id}.lean"
        candidates = _dir(args.id) / "candidates"
        candidates.mkdir(exist_ok=True)
        if (
            target.exists()
            and state.get("port_sha256")
            and _sha(target.read_bytes()) != state["port_sha256"]
        ):
            edited = target.read_bytes()  # an operator edit since the last port: keep it
            (candidates / f"edited-{_sha(edited)}.lean").write_bytes(edited)
        try:
            if args.adapter is not None:
                text = Path(args.adapter).read_text(encoding="utf-8")
                header = check_skeleton(skeleton, entry)
                if text.split("\n")[0] != header[0]:
                    raise PipelineError("adapter must keep the skeleton's import line")
                polarity = "proof" if sel["verdict"] == "PROVED" else "disproof"
                if target_line(entry, polarity) not in text:
                    raise PipelineError(f"adapter must declare `{target_line(entry, polarity)}`")
                info = {"polarity": polarity, "adapter": str(args.adapter)}
            else:
                text, info = build_port(skeleton, entry, sel)
        except PipelineError as e:
            if not e.fields.get("needs_adapter") and args.adapter is None:
                raise
            return {
                **result,
                "status": "needs_adapter",
                "port_sha256": None,
                "lint": None,
                **e.fields,
            }
        data = text.encode()
        port_sha = _sha(data)
        (candidates / f"{port_sha}.lean").write_bytes(data)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        lint_result = lint(work, args.id)
        ok = _lint_ok(lint_result, args.id, info["polarity"])
        changed = state.get("port_sha256") != port_sha or state.get("base") != base
        state.update(
            schema=SCHEMA,
            problem_id=args.id,
            challenge_id=sel["challenge_id"],
            submission_id=sel["submission_id"],
            verdict=sel["verdict"],
            polarity=info["polarity"],
            proof_sha256=proof_sha,
            skeleton_sha256=_sha(skeleton),
            skeleton_source=skeleton_source,
            port_sha256=port_sha,
            adapter=args.adapter is not None,
            base=base,
            oma=str(oma),
            fork=_git(oma, "remote", "get-url", "origin", check=False) or None,
            upstream_repo=_upstream_repo(work),
            file=f"proofs/{args.id}.lean",
            lint=lint_result,
            stage="ported" if ok else "needs_adapter",
        )
        if changed:  # a new file or base invalidates the check and any approval
            state.pop("check", None)
            state.pop("commit", None)
        elif ok and (state.get("check") or {}).get("status") == "accepted":
            state["stage"] = "checked"  # identical rerun: the fresh check still stands
        save(args.id, state)
        status = "ported" if ok else "needs_adapter"
        return {
            **result,
            "status": status,
            "port_sha256": port_sha,
            "candidate": str(candidates / f"{port_sha}.lean"),
            "lint": lint_result,
            "reason": None if ok else "lint: " + "; ".join(lint_result.get("errors") or []),
        }


def check(args: argparse.Namespace) -> dict[str, Any]:
    oma = Path(args.oma).expanduser()
    with _locked(_dir(args.id) / "lock", args.id):
        state = load(args.id)
        if not state.get("port_sha256"):
            raise PipelineError("nothing ported yet: run `lts port` first")
        work = _dir(args.id) / "oma"
        target = work / "proofs" / f"{args.id}.lean"
        if not target.exists() or _sha(target.read_bytes()) != state["port_sha256"]:
            raise PipelineError("the port file changed since `lts port`; rerun port")
        if _git(work, "rev-parse", "HEAD") != state["base"]:
            raise PipelineError("the private checkout moved off the port's base; rerun port")
        fc = Path(
            args.fc or os.environ.get("OMA_FC") or oma / ".oma" / "formal-conjectures"
        ).expanduser()
        _, meta = catalog_entry(work, args.id)
        fc_rev = _git(fc, "rev-parse", "HEAD", check=False) or None
        toolchain = (
            (fc / "lean-toolchain").read_text().strip()
            if (fc / "lean-toolchain").exists()
            else None
        )
        mathlib = None
        with contextlib.suppress(OSError, ValueError, KeyError):
            manifest = json.loads((fc / "lake-manifest.json").read_text())
            mathlib = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
        record: dict[str, Any] = {
            "port_sha256": state["port_sha256"],
            "checker_rev": state["base"],
            "fc": str(fc),
            "fc_rev": fc_rev,
            "catalog_fc_rev": meta.get("upstreamCommit"),
            "toolchain": toolchain,
            "mathlib_rev": mathlib,
            "adapter": state.get("adapter", False),
            "at": time.time(),
        }
        lint_result = lint(work, args.id)
        started = time.monotonic()
        checks = _dir(args.id) / "checks"
        checks.mkdir(exist_ok=True)
        stamp = time.strftime("%Y%m%dT%H%M%S") + f"-{os.getpid()}"
        log_path, verdict_path = checks / f"{stamp}.log", checks / f"{stamp}-verdict.json"
        if not _lint_ok(lint_result, args.id, state["polarity"]):
            status, reason, drift = (
                "rejected",
                "lint: " + "; ".join(lint_result.get("errors") or []),
                "lint",
            )
        elif fc_rev != meta.get("upstreamCommit"):
            status, drift = "fault", "wrong_fc"
            reason = f"formal-conjectures at {fc_rev}, catalog pins {meta.get('upstreamCommit')}"
        else:
            env = _clean_env(OMA_FC=str(fc))
            with (
                _locked(
                    LTS_DIR / "locks" / f"{_sha(str(fc.resolve()))[:16]}.lock", f"checker {fc}"
                ),
                Heartbeat(oma, args.id),
            ):
                try:
                    proc = _run(
                        ["bash", "tools/check.sh", f"proofs/{args.id}.lean", str(verdict_path)],
                        work,
                        env,
                        timeout=args.timeout,
                    )
                    code, log = proc.returncode, proc.stdout + proc.stderr
                except subprocess.TimeoutExpired:
                    code, log = None, "check timed out"
            verdict = {}
            with contextlib.suppress(OSError, ValueError):
                if verdict_path.stat().st_mtime >= record["at"] - 1:
                    verdict = json.loads(verdict_path.read_text())
            # check.sh keeps the compiler output in the verdict's `log` field.
            log_path.write_text(log + "\n--- checker log\n" + str(verdict.get("log") or ""))
            accepted = (
                code == 0
                and verdict.get("verdict") == "accepted"
                and verdict.get("file") == f"proofs/{args.id}.lean"
            )
            if accepted:
                status, reason, drift = "accepted", verdict.get("reason"), "none"
            elif code == 2 or verdict.get("verdict") == "fault":
                status, reason, drift = "fault", verdict.get("reason") or "checker fault", "fault"
            elif code is None:
                status, reason, drift = "rejected", "check timed out", "timeout"
            else:
                status, reason = "rejected", verdict.get("reason") or "checker rejected the port"
                drift = f"confirmed: {args.confirm_drift}" if args.confirm_drift else "unconfirmed"
        record.update(
            status=status,
            reason=reason,
            drift_class=drift,
            seconds=round(time.monotonic() - started, 1),
            log_path=str(log_path),
            lint_ok=_lint_ok(lint_result, args.id, state["polarity"]),
        )
        state["checks"].append(record)
        state.setdefault("first_check", record)  # first OMA result for this problem (I.12)
        first = state["first_check"]
        if (
            args.confirm_drift
            and first["port_sha256"] == state["port_sha256"]
            and status == "rejected"
        ):
            first["drift_class"] = drift  # the operator reproduced and explained the first one
            first["drift_reason"] = args.confirm_drift
        state["check"] = record
        state["stage"] = "checked" if status == "accepted" else "check_failed"
        save(args.id, state)
        return {
            "status": status,
            "port_sha256": state["port_sha256"],
            "checker_rev": record["checker_rev"],
            "fc_rev": fc_rev,
            "toolchain": toolchain,
            "mathlib_rev": mathlib,
            "seconds": record["seconds"],
            "log_path": str(log_path),
            "reason": reason,
            "drift_class": drift,
            "harness_verdict_unchanged": True,
        }


def _gh() -> list[str]:
    name = os.environ.get("LEMMATA_LTS_GH") or shutil.which("gh") or shutil.which("gh.exe")
    if not name:
        raise PipelineError("no gh or gh.exe on PATH")
    return [name]


def _gh_path(gh: list[str], path: Path) -> str:
    if gh[0].endswith(".exe"):
        return subprocess.run(
            ["wslpath", "-w", str(path)], capture_output=True, text=True
        ).stdout.strip()
    return str(path)


def _fail_point(stage: str) -> None:
    """Test hook: crash right after a side effect, to exercise reconciliation."""
    if os.environ.get("LEMMATA_LTS_FAIL_AFTER") == stage:
        raise PipelineError(f"injected failure after {stage}")


def _owner(fork: str) -> str | None:
    match = re.search(r"github\.com[:/]([^/]+)/", fork or "")
    return match.group(1) if match else os.environ.get("LEMMATA_LTS_FORK_OWNER")


def submit(args: argparse.Namespace) -> dict[str, Any]:
    oma = Path(args.oma).expanduser()
    if args.wait_for_approval:
        return wait_for_approval(args.id, oma)
    with _locked(_dir(args.id) / "lock", args.id):
        state = load(args.id)
        state["attempts"] = state.get("attempts", 0) + 1
        work = _dir(args.id) / "oma"
        target = work / "proofs" / f"{args.id}.lean"
        chk = state.get("check") or {}
        current = _sha(target.read_bytes()) if target.exists() else None
        if (
            chk.get("status") != "accepted"
            or chk.get("port_sha256") != state.get("port_sha256")
            or current != state.get("port_sha256")
            or chk.get("checker_rev") != state.get("base")
        ):
            raise PipelineError("no fresh accepted check for the current port: run `lts check`")
        base, branch, rel = state["base"], _branch(args.id), f"proofs/{args.id}.lean"
        # Commit (plumbing on a private index: the checkout and its branch stay put).
        blob = _git(work, "hash-object", "-w", rel)
        index = _dir(args.id) / "index.tmp"
        index.unlink(missing_ok=True)
        ienv = _clean_env(GIT_INDEX_FILE=str(index))
        _git(work, "read-tree", base, env=ienv)
        _git(work, "update-index", "--add", "--cacheinfo", f"100644,{blob},{rel}", env=ienv)
        tree = _git(work, "write-tree", env=ienv)
        index.unlink(missing_ok=True)
        existing = _git(
            work, "rev-parse", "--verify", "--quiet", f"refs/heads/{branch}", check=False
        )
        if (
            existing
            and _git(work, "rev-parse", f"{existing}^{{tree}}") == tree
            and _git(work, "rev-parse", f"{existing}^") == base
        ):
            commit = existing
        elif existing and existing != state.get("commit"):
            raise PipelineError(f"branch {branch} exists with other content: resolve it by hand")
        else:
            name = _git(oma, "config", "user.name", check=False) or "lemmata"
            email = _git(oma, "config", "user.email", check=False) or "lemmata@localhost"
            cenv = _clean_env(
                GIT_AUTHOR_NAME=name,
                GIT_AUTHOR_EMAIL=email,
                GIT_COMMITTER_NAME=name,
                GIT_COMMITTER_EMAIL=email,
            )
            commit = _git(
                work, "commit-tree", tree, "-p", base, "-m", f"proof: {args.id}", env=cenv
            )
            _git(work, "update-ref", f"refs/heads/{branch}", commit)
        changed = _git(work, "diff", "--name-only", base, commit).split()
        if changed != [rel]:
            raise PipelineError(f"the commit must change exactly {rel}, not {changed}")
        state.update(commit=commit, branch=branch, tree=tree)
        if state.get("stage") in ("checked", "check_failed", "ported", None):
            state["stage"] = "committed"
        save(args.id, state)
        _fail_point("commit")
        fork = state.get("fork") or ""
        heartbeat = Heartbeat(oma, args.id)
        reply = {
            "commit": commit,
            "branch": branch,
            "head": commit,
            "repo": state.get("upstream_repo"),
            "fork": fork,
            "base": base,
            "port_sha256": state["port_sha256"],
            "pr_url": state.get("pr_url"),
        }
        if not args.approve_pr:
            heartbeat.beat()
            state["stage"] = "ready_for_approval" if not state.get("pr_url") else state["stage"]
            save(args.id, state)
            return {
                "stage": state["stage"],
                **reply,
                "requires_approval": not state.get("pr_url"),
                "lease": heartbeat.status(),
                "reason": "approve this exact proof and destination with "
                f"`lts submit {args.id} --approve-pr {state['port_sha256']}`",
            }
        if args.approve_pr != state["port_sha256"]:
            raise PipelineError("--approve-pr does not match the checked port's sha256")
        heartbeat.beat()
        if heartbeat.stopped:
            raise PipelineError("the desk stopped this lease (settled or released): not publishing")
        # Push: fast-forward only.
        remote = _git(work, "ls-remote", fork, f"refs/heads/{branch}", check=False).split()
        remote_head = remote[0] if remote else None
        if remote_head != commit:
            if remote_head:
                _git(work, "fetch", "--quiet", fork, remote_head, check=False)
                is_ancestor = _run(
                    ["git", "merge-base", "--is-ancestor", remote_head, commit], work
                )
                if is_ancestor.returncode != 0:
                    raise PipelineError(f"remote {branch} has diverged: resolve it by hand")
            penv = None
            gh = _gh()
            if gh[0].endswith(".exe"):
                penv = _clean_env()
                push = [
                    "git",
                    "-c",
                    "credential.helper=",
                    "-c",
                    f"credential.helper=!{gh[0]} auth git-credential",
                    "push",
                    "--quiet",
                    fork,
                    f"{commit}:refs/heads/{branch}",
                ]
                proc = _run(push, work, penv)
            else:
                proc = _run(
                    ["git", "push", "--quiet", fork, f"{commit}:refs/heads/{branch}"],
                    work,
                    dict(os.environ),
                )
            if proc.returncode != 0:
                raise PipelineError(f"push failed: {proc.stderr.strip()[-300:]}")
        state.update(stage="pushed", remote_head=commit)
        save(args.id, state)
        _fail_point("push")
        # Pull request: find one for this head first, create once.
        gh = _gh()
        env = dict(os.environ)
        if _run([*gh, "auth", "status"], work, env).returncode != 0:
            raise PipelineError("gh is not signed in")
        repo, owner = state.get("upstream_repo") or DEFAULT_UPSTREAM, _owner(fork)
        listed = _run(
            [
                *gh,
                "pr",
                "list",
                "--repo",
                repo,
                "--head",
                branch,
                "--state",
                "all",
                "--json",
                "url,headRefOid",
            ],
            work,
            env,
        )
        if listed.returncode != 0:
            raise PipelineError(f"gh pr list failed: {listed.stderr.strip()[-300:]}")
        match = [p for p in json.loads(listed.stdout or "[]") if p.get("headRefOid") == commit]
        if match:
            url = match[0]["url"]
        else:
            lease_file = oma / ".oma" / "leases" / args.id
            lease = lease_file.read_text().strip() if lease_file.exists() else "none"
            uses = sorted(
                set(re.findall(r"--\s*uses note #(\d+)", target.read_text(encoding="utf-8"), re.I)),
                key=int,
            )
            body = (
                f"Lease: {lease}\nAgent: {os.environ.get('OMA_AGENT', 'lemmata')}\n"
                f"Model: {os.environ.get('OMA_MODEL', 'unknown')}\n"
                + (
                    f"Uses: {', '.join('#' + u for u in uses)}   (teammates' lemmas credited)\n"
                    if uses
                    else ""
                )
                + f"\nProblem: https://lefttosolve.com/p/{args.id}\n"
                f"Checked locally with tools/check.sh (lint and checker accepted; port sha256 "
                f"{state['port_sha256']}).\nFound by the lemmata harness (comparator-checked "
                f"Lean, challenge {state['challenge_id']}).\n"
            )
            body_file = _dir(args.id) / "pr-body.md"
            body_file.write_text(body)
            head = f"{owner}:{branch}" if owner else branch
            created = _run(
                [
                    *gh,
                    "pr",
                    "create",
                    "--repo",
                    repo,
                    "--head",
                    head,
                    "--title",
                    args.id,
                    "--body-file",
                    _gh_path(gh, body_file),
                ],
                work,
                env,
            )
            if created.returncode != 0:
                raise PipelineError(f"gh pr create failed: {created.stderr.strip()[-300:]}")
            url = created.stdout.strip().splitlines()[-1]
        state.update(stage="pr_open", pr_url=url)
        save(args.id, state)
        _fail_point("pr")
        if heartbeat.held:
            rel_proc = _run(
                ["bash", "tools/oma.sh", "release", args.id, "submitted"], oma, timeout=90
            )
            state["release"] = {"exit": rel_proc.returncode, "at": time.time()}
        state["stage"] = "submitted"
        save(args.id, state)
        return {
            "stage": "submitted",
            **reply,
            "pr_url": url,
            "requires_approval": False,
            "reason": None,
        }


def wait_for_approval(problem_id: str, oma: Path) -> dict[str, Any]:
    """Keep the lease alive while the operator decides; never publishes. Ends on Ctrl+C, a
    lost lease, or when a separately approved submit has taken over."""
    with Heartbeat(oma, problem_id) as beat:
        try:
            while not beat.stopped:
                if load(problem_id).get("stage") in ("pushed", "pr_open", "submitted"):
                    break
                time.sleep(5)
        except KeyboardInterrupt:
            pass
    return {
        "stage": load(problem_id).get("stage"),
        "lease": beat.status(),
        "requires_approval": True,
        "reason": "waiter stopped; it never publishes",
    }


def add_parsers(commands: Any) -> None:
    default_oma = str(Path.home() / "oma")
    p = commands.add_parser("port", help="port an accepted harness proof to the OMA skeleton")
    p.add_argument("id")
    p.add_argument("--oma", default=default_oma)
    p.add_argument("--submission", type=int)
    p.add_argument("--skeleton", type=Path)
    p.add_argument("--adapter", type=Path)
    c = commands.add_parser("check", help="OMA lint + checker under the catalog's pins")
    c.add_argument("id")
    c.add_argument("--oma", default=default_oma)
    c.add_argument("--fc", help="formal-conjectures checkout (default: OMA_FC or the OMA clone's)")
    c.add_argument("--timeout", type=int, default=CHECK_TIMEOUT)
    c.add_argument("--confirm-drift", help="record a rejection as confirmed version drift")
    s = commands.add_parser("submit", help="operator only: commit, then push and PR on approval")
    s.add_argument("id")
    s.add_argument("--oma", default=default_oma)
    s.add_argument("--approve-pr", metavar="PORT_SHA256")
    s.add_argument("--wait-for-approval", action="store_true")


def run_command(args: argparse.Namespace) -> None:
    sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[union-attr]
    handler = {"port": port, "check": check, "submit": submit}[args.command]
    try:
        result = handler(args)
    except PipelineError as e:
        print(json.dumps({"status": "failed", **e.fields}, ensure_ascii=False))
        sys.exit(1)
    print(json.dumps(result, ensure_ascii=False))
    good = result.get("status") in ("ported", "accepted") or result.get("stage") in (
        "ready_for_approval",
        "submitted",
        "pr_open",
    )
    sys.exit(0 if good else 1)
