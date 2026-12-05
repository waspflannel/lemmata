"""Exact Python predicate verification, run in a fresh sandbox independent of search."""

from __future__ import annotations

import itertools
import json
import math
import sys
import time
from fractions import Fraction


def convert(var, raw, graph_vertices=None):
    kind = var.get("type", "int")
    if kind in ("int", "nat", "pos"):
        if isinstance(raw, bool) or not isinstance(raw, (int, str)):
            raise ValueError(f"{var['name']}: integer expected")
        value = int(raw)
        if (kind == "nat" and value < 0) or (kind == "pos" and value <= 0):
            raise ValueError(f"{var['name']}: outside {kind}")
    elif kind == "rat":
        value = Fraction(str(raw))
    elif kind == "bool":
        if not isinstance(raw, bool):
            raise ValueError(f"{var['name']}: bool expected")
        value = raw
    elif kind == "list[int]":
        if not isinstance(raw, list) or not all(type(x) is int for x in raw):
            raise ValueError(f"{var['name']}: list of integers expected")
        value = list(raw)
    elif kind == "list[list[int]]":  # operation tables and matrices (Mace4, GAP)
        if not isinstance(raw, list) or not all(
            isinstance(row, list) and all(type(x) is int for x in row) for row in raw
        ):
            raise ValueError(f"{var['name']}: list of integer lists expected")
        value = [list(row) for row in raw]
    elif kind == "graph6":
        import networkx

        value = networkx.from_graph6_bytes(str(raw).encode())
        if graph_vertices is not None and len(value) != graph_vertices:
            raise ValueError("witness has the wrong number of vertices")
    else:
        raise ValueError(f"unknown variable type {kind}")
    if var.get("min") is not None and value < var["min"]:
        raise ValueError(f"{var['name']} below min")
    if var.get("max") is not None and value > var["max"]:
        raise ValueError(f"{var['name']} above max")
    return value


def evaluate(ns, variables, witness, *, skip_vacuous=False, graph_vertices=None):
    if sorted(v["name"] for v in variables) != sorted(witness):
        raise ValueError("witness must give exactly the declared variables")
    args = {v["name"]: convert(v, witness[v["name"]], graph_vertices) for v in variables}
    hyps = ns["hypotheses"](**args)
    hyps = list(hyps) if isinstance(hyps, (list, tuple)) else [hyps]
    # An implication is vacuous outside the hypotheses. Avoid partial conclusions there.
    held = all(h is True for h in hyps)
    concl = None if skip_vacuous and not held else ns["conclusion"](**args)
    return held, hyps, concl


def assignments(domain, variables):
    if domain["kind"] == "cases":
        yield from domain["cases"]
    elif domain["kind"] == "graphs":
        import networkx as nx

        n = domain["vertices"]
        edges = list(itertools.combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            graph = nx.empty_graph(n)
            graph.add_edges_from(e for i, e in enumerate(edges) if mask & (1 << i))
            yield {variables[0]["name"]: nx.to_graph6_bytes(graph, header=False).strip().decode()}
    else:
        # Mixed radix avoids materializing every axis of a large finite box.
        widths = [max(0, v["max"] - v["min"] + 1) for v in variables]
        for index in range(math.prod(widths)):
            point = {}
            for v, width in zip(reversed(variables), reversed(widths), strict=True):
                index, digit = divmod(index, width)
                point[v["name"]] = v["min"] + digit
            yield point


def verify_domain(job):
    deadline = time.monotonic() + job["timeout"]
    ns = {}
    exec(job["predicate"], ns)
    if not all(callable(ns.get(k)) for k in ("hypotheses", "conclusion")):
        raise ValueError("predicate must define hypotheses and conclusion")
    checked = 0
    for candidate in assignments(job["domain"], job["variables"]):
        if time.monotonic() >= deadline:
            return {"outcome": "timed_out", "evaluated": checked}
        try:
            held, hyps, concl = evaluate(ns, job["variables"], candidate, skip_vacuous=True)
            if any(type(h) is not bool for h in hyps) or (held and type(concl) is not bool):
                raise ValueError("finite replay requires Boolean hypotheses and conclusion")
        except Exception as exc:
            return {"outcome": "error", "evaluated": checked, "point": candidate, "error": str(exc)}
        checked += 1
        if held and concl is False:
            return {"outcome": "lemma_refuted", "evaluated": checked, "witness": candidate}
    return {"outcome": "no_witness_in_domain", "evaluated": checked}


if __name__ == "__main__":
    job = json.load(sys.stdin)
    ns = {}
    exec(job["predicate"], ns)
    held, hyps, concl = evaluate(
        ns, job["variables"], job["witness"], graph_vertices=job.get("graph_vertices")
    )
    print(
        json.dumps(
            {
                "hypotheses": [repr(h) for h in hyps],
                "all_hypotheses_true": held,
                "conclusion": repr(concl),
                "conclusion_false": concl is False,
            }
        )
    )
