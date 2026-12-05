"""Verdict hardening, check 1: what must hold before a lemma is recorded as proved or a
PROVED/DISPROVED verdict is accepted, independent of the warm REPL.

- Text rules (`common.scan_certificate`): no sorry/axiom/unsafe, no elaborator tricks
  (macros, notation, instances, `run_cmd`, `@[implemented_by]`, check-disabling options), the
  native_decide policy. Callers run them first.
- `replay`: a fresh Lake project on the read-only verification Mathlib builds the source,
  `leanchecker` (lean4checker, shipped with the toolchain) replays the module's .olean in the
  kernel, and a separate `Audit.lean` that imports it prints every declaration's axioms and
  checks each pinned statement (`example : (statement) := @name`). The build's own success
  is not trusted: a `run_cmd` under `debug.skipKernelTC` builds a `False` proof that
  `#print axioms` calls axiom-free; leanchecker rejects it.
- Verdicts keep comparator as the judge (statement match against the frozen Challenge,
  permitted axioms, kernel replay of its export); `verdict_server` adds the frozen-id check
  and records the same kind of check record.

Every result is a record {passed, reason?, checks: {name: {...}}, seconds} stored with the
lemma (board.lemma_checks) or the submission (verdicts.db), and shown on the Learn page.
"""

from __future__ import annotations

import re
import shutil
import time
from fractions import Fraction
from typing import Any

from .common import (
    ALLOWED_AXIOMS,
    CHECKS,
    VERIFY_PROJECT,
    confined,
    exclusive,
    extra_imports,
    sha256,
)

# Closes a goal about concrete numbers; `done` makes a partial simplification fail over.
CLOSER = "first | decide | (norm_num; done) | (simp; done) | omega"
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def _fail(record: dict[str, Any], check: str, reason: str, started: float) -> dict[str, Any]:
    record["checks"].setdefault(check, {})["passed"] = False
    record.update(passed=False, reason=f"{check}: {reason}", seconds=_since(started))
    return record


def _since(started: float) -> float:
    return round(time.monotonic() - started, 1)


def _tail(out: str, err: str) -> str:
    lines = [ln for ln in (out + err).splitlines() if not ln.startswith(("[landrun", "⚠", "✔"))]
    return "\n".join(lines)[-1500:]


def _opens(text: str) -> list[str]:
    """Top-level `open` commands (not `open … in`), re-issued in Audit.lean so pinned
    statements elaborate with the names they were written against."""
    return [
        line
        for line in text.splitlines()
        if re.match(r"open\b", line) and not re.search(r"\bin\s*$", line)
    ]


def replay(
    c: dict[str, Any] | None, body: str, names: list[str], pins: dict[str, str]
) -> dict[str, Any]:
    """Replay `body` (Lean text after the frozen prefix of challenge `c`: dependency sources,
    then the new code) in a fresh sandboxed process. `names`: declarations whose axioms are
    audited; `pins`: {name: statement} each must have, checked after import."""
    from . import verdict_server

    started = time.monotonic()
    record: dict[str, Any] = {
        "passed": False,
        "checks": {
            "text_rules": {"passed": True},
            "native_decide": CHECKS["native_decide"],
            "repl": {"passed": True, "note": "warm REPL check (not trusted alone)"},
        },
    }
    if c is not None:
        frozen = verdict_server.frozen_ok(c)
        record["checks"]["frozen_statement"] = {"passed": frozen, "challenge": c["id"]}
        if not frozen:
            return _fail(
                record, "frozen_statement", "stored challenge does not hash to its id", started
            )
    if not CHECKS["replay_lemmas"]:
        record["checks"]["kernel_replay"] = {"passed": None, "skipped": "replay_lemmas = false"}
        record.update(passed=True, seconds=_since(started))
        return record
    if c is not None:
        imports = verdict_server._imports(c, solution=True)
        prefix = verdict_server._prefix(c)
        library = c["library"]
    else:  # not a frozen challenge (smoke tests)
        modules = ["Mathlib", *extra_imports(VERIFY_PROJECT)]
        imports, prefix, library = "\n".join(f"import {m}" for m in modules) + "\n\n", "", {}
    timeout = int(CHECKS["replay_timeout_s"])
    with exclusive():
        directory = verdict_server._project("replay", library)
        (directory / "Solution.lean").write_text(f"{imports}{prefix}\n{body}\n")
        step = time.monotonic()
        code, out, err = confined(["lake", "build", "Solution"], directory, timeout)
        record["checks"]["elaboration"] = {"passed": code == 0, "seconds": _since(step)}
        if code != 0:
            return _fail(record, "elaboration", _tail(out, err) or "timed out", started)
        step = time.monotonic()
        code, out, err = confined(["lake", "env", "leanchecker", "Solution"], directory, timeout)
        record["checks"]["kernel_replay"] = {
            "passed": code == 0,
            "tool": "leanchecker (fresh process, .olean replay)",
            "seconds": _since(step),
        }
        if code != 0:
            return _fail(record, "kernel_replay", _tail(out, err) or "timed out", started)
        audit = ["import Solution", *_opens(prefix + "\n" + body)]
        audit += [f"#print axioms {name}" for name in names]
        audit += [f"example : ({stmt}) := @{name}" for name, stmt in pins.items()]
        (directory / "Audit.lean").write_text("\n".join(audit) + "\n")
        step = time.monotonic()
        code, out, err = confined(["lake", "env", "lean", "Audit.lean"], directory, timeout)
    found = {
        m[1].strip("«»"): [a.strip() for a in (m[2] or "").split(",") if a.strip()]
        for m in AXIOMS.finditer(out)
    }
    missing = [n for n in names if n not in found]
    bad = sorted({a for axioms in found.values() for a in axioms} - set(ALLOWED_AXIOMS))
    record["checks"]["axioms"] = {
        "passed": not missing and not bad,
        "allowed": list(ALLOWED_AXIOMS),
        "found": found,
    }
    if pins:
        record["checks"]["statement"] = {
            "passed": code == 0,
            "pinned": {name: sha256(stmt) for name, stmt in pins.items()},
            "how": "example : (pinned statement) := @name, after import, in a fresh process",
        }
    if bad:
        return _fail(record, "axioms", f"not allowed: {bad}", started)
    if code != 0:
        check = "statement" if pins else "axioms"
        return _fail(record, check, _tail(out, err) or "timed out", started)
    if missing:
        return _fail(record, "axioms", f"no axiom report for {missing}", started)
    shutil.rmtree(directory, ignore_errors=True)  # failed replays stay for inspection
    record.update(passed=True, seconds=_since(started))
    return record


def summary(record: dict[str, Any] | None) -> str:
    """One line: which checks ran and passed, for prompts, logs and the Learn page."""
    if not record:
        return "no check record (registered before verdict hardening)"
    marks = []
    for name, check in record.get("checks", {}).items():
        if isinstance(check, dict):
            state = check.get("passed")
            marks.append(f"{name} {'✓' if state else 'skipped' if state is None else '✗'}")
        else:
            marks.append(f"{name}={check}")
    head = "passed" if record.get("passed") else f"FAILED ({record.get('reason', '?')})"
    return f"{head}: " + ", ".join(marks)


# --- Lean texts built from concrete values (witnesses, cheap-pass hits) -----------------


def lean_value(raw: Any) -> str | None:
    """A Lean literal for a witness value (elaborated against the binder type), or None."""
    if isinstance(raw, bool):
        return "true" if raw else "false"
    if isinstance(raw, int):
        return str(raw) if raw >= 0 else f"({raw})"
    if isinstance(raw, list):
        items = [lean_value(x) for x in raw]
        return None if None in items else "[" + ", ".join(i for i in items if i) + "]"
    if isinstance(raw, str | float):
        try:
            q = Fraction(str(raw))
        except (ValueError, ZeroDivisionError):
            return None
        if q.denominator == 1:
            return lean_value(q.numerator)
        return f"(({q.numerator}) / {q.denominator})"
    return None


def refute_proof(values: list[str], unfold_claim: bool = False) -> str:
    """Term proof of `¬ (∀ x₁ … xₖ, P)` from values for the leading binders."""
    unfold = "\n  unfold Claim at h" if unfold_claim else ""
    return f"fun h => by{unfold}\n  have hw := h {' '.join(values)}\n  revert hw\n  {CLOSER}"


def exists_proof(values: list[str], unfold_claim: bool = False) -> str:
    """Term proof of `∃ x₁ … xₖ, P` from values for the leading binders."""
    if unfold_claim:
        return f"by\n  unfold Claim\n  exact ⟨{', '.join(values)}, by {CLOSER}⟩"
    return f"⟨{', '.join(values)}, by {CLOSER}⟩"


def witness_claim_neg(c: dict[str, Any], witness: dict[str, Any]) -> str | None:
    """`theorem claim_neg : ¬ Claim` from a replayed witness, its values passed in the frozen
    variable order; None when a value has no Lean literal (graph6)."""
    values = [lean_value(witness.get(v["name"])) for v in c["variables"] or []]
    if not values or None in values or any(v.get("type") == "graph6" for v in c["variables"]):
        return None
    return f"theorem claim_neg : ¬ Claim := {refute_proof([v for v in values if v], True)}\n"
