"""#12 decision gate: is a second, LTS-pinned Lean project worth provisioning? (I.12)

  lemmata-mcp lts decide [--journals DIR]    one JSON object: sample, drift, exclusions, decision

Reads the H.3 journals (STATE/lts/*/state.json). Sample: the first ten distinct Left to Solve
problems, in order of their first OMA check, that have a comparator-accepted harness proof, a
port that passed OMA's lint, and a conclusive first checker result (accepted or rejected).
Each problem counts once (its first check). Drift counts only when that first rejection was
confirmed by the operator as version-dependent (`lts check --confirm-drift`). Adapter
mistakes, checker faults, lint failures, timeouts and unavailable dependencies are excluded
and listed. Decision: fewer than ten → `insufficient sample`; at least two drifted →
`enable` (bring the prepared target-project scope back for a scheduling decision; nothing is
provisioned automatically); otherwise `keep target check only`. Advisory: it changes no
verdict and starts no setup.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

from .common import STATE

SAMPLE = 10
ENABLE_AT = 2


def classify(journal: dict[str, Any]) -> tuple[str, str | None]:
    """('sample' | 'excluded', reason) for one problem's journal."""
    first = journal.get("first_check")
    if not journal.get("submission_id") or not journal.get("proof_sha256"):
        return "excluded", "no comparator-accepted harness proof"
    if not first:
        return "excluded", "not checked yet"
    drift = str(first.get("drift_class") or "")
    if first.get("status") == "fault" or drift in ("fault", "wrong_fc"):
        return "excluded", f"checker fault ({first.get('reason')})"
    if drift == "lint" or not first.get("lint_ok", True):
        return "excluded", "port failed OMA lint"
    if drift == "timeout":
        return "excluded", "checker timeout (inconclusive)"
    if (
        first.get("status") == "rejected"
        and first.get("adapter")
        and not drift.startswith("confirmed")
    ):
        return "excluded", "adapter mistake"
    if first.get("status") not in ("accepted", "rejected"):
        return "excluded", f"inconclusive ({first.get('status')})"
    return "sample", None


def decide(journals: list[dict[str, Any]]) -> dict[str, Any]:
    by_problem: dict[str, dict[str, Any]] = {}
    for j in journals:  # one journal per problem; repeated checks live inside it
        pid = j.get("problem_id")
        if pid and pid not in by_problem:
            by_problem[pid] = j
    sample, excluded = [], []
    ordered = sorted(by_problem.values(), key=lambda j: (j.get("first_check") or {}).get("at") or 0)
    for j in ordered:
        kind, reason = classify(j)
        if kind == "excluded":
            excluded.append({"problem_id": j["problem_id"], "reason": reason})
            continue
        first = j["first_check"]
        drifted = first["status"] == "rejected" and str(first.get("drift_class")).startswith(
            "confirmed"
        )
        sample.append({
            "problem_id": j["problem_id"], "first_status": first["status"],
            "drift": drifted, "drift_reason": first.get("drift_reason"),
            "toolchain": first.get("toolchain"), "catalog_fc_rev": first.get("catalog_fc_rev"),
        })  # fmt: skip
    window = sample[:SAMPLE]
    drift = sum(s["drift"] for s in window)
    if len(window) < SAMPLE:
        decision = "insufficient sample"
    elif drift >= ENABLE_AT:
        decision = "enable"
    else:
        decision = "keep target check only"
    return {
        "threshold": f"enable at >= {ENABLE_AT} confirmed drifts among the first {SAMPLE}",
        "sample_size": len(window),
        "drift": drift,
        "numerator_denominator": f"{drift}/{len(window)}",
        "decision": decision,
        "sample": window,
        "beyond_window": len(sample) - len(window),
        "exclusions": excluded,
        "provisioned": False,
    }


def load(directory: Path) -> list[dict[str, Any]]:
    out = []
    for path in sorted(directory.glob("*/state.json")):
        try:
            out.append(json.loads(path.read_text(encoding="utf-8")))
        except (OSError, ValueError):
            continue
    return out


def main(argv: list[str]) -> None:
    parser = argparse.ArgumentParser(prog="lemmata-mcp lts decide", description=__doc__)
    parser.add_argument("--journals", type=Path, default=STATE / "lts")
    args = parser.parse_args(argv)
    sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[union-attr]
    print(json.dumps(decide(load(args.journals)), ensure_ascii=False))
