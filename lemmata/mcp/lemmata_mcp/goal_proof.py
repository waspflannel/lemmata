"""Goal-tree certificate assembly, shared by the lean server (`goal_certificate`) and the
verdict server (`submit_verdict(use_goal_certificate=True)`).

The assembled text is exactly what `goal_certificate` returned before #1: the goal lemmas and
everything they were checked against in dependency order, each without its leading copy of
the frozen prefix, then `theorem claim : Claim := <root lemma>` (or `claim_neg`) and a
newline. It is evidence for the comparator, never a verdict: the verdict server passes the
same in-memory text through its usual equivalence, scan and comparator checks.
"""

from __future__ import annotations

import hashlib
import json
from contextlib import closing
from typing import Any

from . import board

CERT_TAG = "goal-cert-v1"


def certificate_sha256(problem: str, verdict: str, proof: str) -> str:
    """Lowercase SHA-256 of the UTF-8 compact JSON ["goal-cert-v1", problem, verdict, proof]."""
    payload = json.dumps(
        [CERT_TAG, problem, verdict, proof], ensure_ascii=False, separators=(",", ":")
    )
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def assemble(problem: str, prefix: str) -> dict[str, Any]:
    """The certificate of `problem`'s terminal root goal, read in one transaction.

    Returns {verdict, root_id, lemma_ids, proof, sha256}, or {verdict: None, reason} when the
    root is not closed or refuted. Raises ValueError for a broken chain: a missing row, a
    cycle, a dependency of another challenge or one that is not proved.
    """
    with closing(board.connect()) as db:
        db.execute("BEGIN")  # one read snapshot for the root and every source
        try:
            root = board.root_goal(problem, db)
            if root is None or root["status"] not in ("closed", "refuted"):
                status = root["status"] if root else "not created yet"
                return {"verdict": None, "reason": f"the root goal is {status}"}
            if root["lemma_id"] is None:
                raise ValueError("the terminal root goal has no lemma")
            chain = board.lemma_chain([root["lemma_id"]], db)
            for lemma_id in chain:
                row = board.lemma_row(lemma_id, db)
                if row["problem"] != problem:
                    raise ValueError(f"lemma {lemma_id} belongs to another challenge")
                if row["status"] != "proved" or not row["lean_source"]:
                    raise ValueError(f"lemma {lemma_id} is not proved")
            name = board.lemma_row(root["lemma_id"], db)["name"]
            body = board.lemma_sources(chain, prefix, db)
        finally:
            db.execute("ROLLBACK")
    if root["status"] == "closed":
        verdict, final = "PROVED", f"theorem claim : Claim := {name}"
    else:
        verdict, final = "DISPROVED", f"theorem claim_neg : ¬ Claim := {name}"
    proof = f"{body}\n\n{final}\n"
    return {
        "verdict": verdict,
        "root_id": root["id"],
        "lemma_ids": chain,
        "proof": proof,
        "sha256": certificate_sha256(problem, verdict, proof),
    }
