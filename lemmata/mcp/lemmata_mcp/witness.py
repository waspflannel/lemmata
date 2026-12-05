"""Bounded witness discovery and independent replay of the stated executable claim."""

from __future__ import annotations

import json
import math
import time
from contextlib import closing
from typing import Any

from . import board, verdict_server
from .common import run_job, sha256, tool_path


def search(
    predicate: str | None,
    variables: list[dict[str, Any]] | None,
    max_bound: int | None,
    cases: list[dict[str, Any]] | None,
    timeout_s: int,
    problem: str | None,
    lemma_id: int | None,
    replay_only: bool,
) -> dict[str, Any]:
    if lemma_id is not None and board.lemma_row(lemma_id)["problem"] != problem:
        raise ValueError("lemma_id must belong to the supplied problem")
    source = "supplied_predicate"
    if predicate is None:
        if not problem or variables is not None:
            raise ValueError("frozen replay needs problem and uses its own variables")
        challenge = verdict_server._challenge(problem)
        predicate, variables = challenge["predicate"], challenge["variables"]
        source = "frozen_predicate"
    if not predicate or not variables:
        raise ValueError("an executable predicate and typed variables are required")
    if timeout_s <= 0 or (cases is None) == (max_bound is None):
        raise ValueError("give a positive timeout and exactly one of max_bound or cases")
    names = [v["name"] for v in variables]
    if len(set(names)) != len(names):
        raise ValueError("variable names must be distinct")

    job: dict[str, Any] = {"predicate": predicate}
    if cases is not None:
        expected_count = len(cases)
        domain: dict[str, Any] = {"kind": "cases", "cases": cases}
        job["kind"] = "verify_domain"
        scope = {
            "kind": "cases",
            "count": len(cases),
            "cases_sha": sha256(json.dumps(cases, sort_keys=True)),
        }
    else:
        if max_bound is None or max_bound < 0:
            raise ValueError("max_bound must be nonnegative")
        if len(variables) == 1 and variables[0].get("type") == "graph6":
            if max_bound > 62 or any(variables[0].get(k) is not None for k in ("min", "max")):
                raise ValueError("give a graph vertex count between 0 and 62")
            domain = {"kind": "graphs", "vertices": max_bound}
            expected_count = 1 << (max_bound * (max_bound - 1) // 2)
            geng = tool_path("geng")
            # The exhaustive labelled replay also works without nauty, including n=0.
            job.update(
                kind="graphs" if geng and max_bound else "verify_domain",
                graph_name=names[0],
                n=max_bound,
                geng=str(geng),
                flags=[],
                res=0,
                mod=1,
            )
        else:
            bounded = []
            for v in variables:
                kind = v.get("type", "int")
                if kind not in ("int", "nat", "pos"):
                    raise ValueError("use explicit cases for this variable type")
                if any(v.get(k) is not None and type(v[k]) is not int for k in ("min", "max")):
                    raise ValueError("integer bounds required")
                lo = max(
                    -max_bound,
                    v["min"] if v.get("min") is not None else -max_bound,
                    {"int": -max_bound, "nat": 0, "pos": 1}[kind],
                )
                hi = min(max_bound, v["max"] if v.get("max") is not None else max_bound)
                bounded.append({**v, "min": lo, "max": hi})
            variables = bounded
            domain = {"kind": "integer_box", "max_bound": max_bound}
            expected_count = math.prod(max(0, v["max"] - v["min"] + 1) for v in bounded)
            job.update(kind="enumerate" if expected_count else "verify_domain", max_bound=max_bound)
        scope = domain.copy()
    scope["variables"] = variables
    scope_sha = sha256(json.dumps(scope, sort_keys=True))
    bounds = {**scope, "scope_sha": scope_sha, "predicate_sha": sha256(predicate), "source": source}
    claim: dict[str, Any] = {"predicate": predicate, "variables": variables}
    if domain["kind"] == "graphs":
        claim["graph_vertices"] = max_bound
    job.update(variables=variables, domain=domain)
    if replay_only:
        job["kind"] = "verify_domain"
    deadline = time.monotonic() + timeout_s
    result: dict[str, Any] = {"scope": bounds, "passes": []}

    def finish(outcome: str, **details: Any) -> dict[str, Any]:
        result.update(outcome=outcome, **details)
        if problem:
            result["coverage_id"] = board.add_coverage(
                problem,
                lemma_id,
                "witness_search",
                "witness-search/1",
                bounds,
                {},
                [],
                outcome,
                {"passes": result["passes"]},
                result.get("witness"),
                None,
                mark_refuted=False,
            )
        return result

    def confirmed(witness: dict, origin: str, checked: dict) -> dict:
        return finish(
            "lemma_refuted",
            witness=witness,
            origin=origin,
            certificate={
                "kind": "independent_witness_replay",
                "scope_sha": scope_sha,
                "predicate_sha": bounds["predicate_sha"],
                **checked,
            },
        )

    if problem and not replay_only:
        with closing(board.connect()) as db:
            saved = db.execute(
                "SELECT witness FROM coverage WHERE problem=? AND generator='witness_search' "
                "AND outcome='lemma_refuted' AND json_extract(bounds,'$.scope_sha')=? "
                "GROUP BY witness ORDER BY MAX(id) DESC LIMIT 8",
                (problem, scope_sha),
            ).fetchall()
        for row in saved:
            witness = json.loads(row["witness"])
            if not isinstance(witness, dict) or (
                cases is not None
                and not any(
                    json.dumps(case, sort_keys=True) == json.dumps(witness, sort_keys=True)
                    for case in cases
                )
            ):
                continue
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                return finish("timed_out", phase="saved_examples")
            checked = verdict_server._replay(claim, witness, timeout=remaining)
            if checked["replayed"]:
                return confirmed(witness, "saved_example", checked)

    while True:
        phase = job["kind"]
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return finish("timed_out", phase=phase)
        # Let cooperative jobs flush their partial counts before the hard deadline.
        grace = min(0.5, remaining / 4)
        data = run_job(job, remaining - grace, grace_s=grace)
        outcome = data.get("outcome", "error")
        result["passes"].append(
            {
                "phase": phase,
                **{k: data[k] for k in ("evaluated", "completed_level", "errors") if k in data},
            }
        )
        if "hard timeout" in str(data.get("error", "")):
            return finish("timed_out", phase=phase, reason=data["error"])
        if phase == "graphs" and data.get("error") == "predicate is not isomorphism-invariant":
            job["kind"] = "verify_domain"
            continue
        if outcome in ("timed_out", "error"):
            return finish(outcome, phase=phase, reason=data.get("error") or data.get("first_error"))
        if outcome == "lemma_refuted":
            if phase == "verify_domain":
                witness = data["witness"]
            else:
                first = data["witnesses"][0]
                witness = first["shrunk"] if phase == "enumerate" else {names[0]: first["graph6"]}
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                return finish("timed_out", phase="witness_replay", candidate=witness)
            checked = verdict_server._replay(claim, witness, timeout=remaining)
            if checked["replayed"]:
                return confirmed(witness, phase, checked)
            outcome = "timed_out" if time.monotonic() >= deadline else "error"
            return finish(outcome, phase="witness_replay", candidate=witness, replay=checked)
        if outcome != "no_witness_in_domain":
            return finish("error", reason="unexpected search outcome", phase=phase)
        if phase == "verify_domain":
            if data.get("evaluated") != expected_count:
                return finish("error", phase=phase, reason="finite replay covered the wrong count")
            return finish(
                outcome,
                certificate={
                    "kind": "exhaustive_python_replay",
                    "evaluated": data["evaluated"],
                    **bounds,
                },
            )
        job["kind"] = "verify_domain"
