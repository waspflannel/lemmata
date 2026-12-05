"""Cheap pass: bounded, model-free attempts on each open goal before a round starts
(`lemmata-mcp goals cheap <id> --round N`, run by rounds.ps1 before the round's `begin`
snapshot, so nothing here counts toward progress or stall accounting).

Per open leaf, within `[lemmata.cheap_pass]` budgets:
1. Lean automation sweep: each tactic alone through `lean.goal_close` (per-tactic timeout).
2. SMT: z3 (when the `z3` module is importable) on the statement translated from Lean, for a
   counterexample model, an existential witness or a validity hint.
3. Brute force: the translated statement evaluated in Python over small parameter ranges,
   smallest values first; for the root, also the frozen Python predicate (triage's ladder).

Nothing found here is trusted: a counterexample becomes a `goal_refute` proof
(`have hw := h <values>`, then decide/norm_num/simp/omega), a witness a `goal_close` proof,
a closing tactic a `goal_close` proof, each Lean-checked and replayed (audit.replay); a
resolved root is submitted with `use_goal_certificate`, so comparator judges it. The
translation covers ℕ/ℤ arithmetic (+ - * / % ^, ∣, |x|, casts, Nat truncated subtraction),
∀/∃ prefixes with binder predicates, bounded inner quantifiers, and Prime/Even/Odd/gcd/lcm/
factorial/sqrt/min/max. Anything else is reported as not translatable.
"""

from __future__ import annotations

import importlib.util
import itertools
import json
import math
import re
import time
from typing import Any

from . import audit, board, verdict_server
from .common import CHEAP_PASS, sha256

# --- Lean statement fragment -> tree ----------------------------------------------------


class Unsupported(Exception):
    """Outside the translated fragment (or a value too large to evaluate)."""


TOKEN = re.compile(
    r"\s*(?:(\d+)|([A-Za-z_][\w'₀-₉]*(?:\.[A-Za-z_][\w'₀-₉]*)*)"
    r"|(<->|->|<=|>=|!=|[∀∃,:()→↔∧∨¬=≠<≤>≥∣+\-*/%^!|ℕℤ∈↑]))"
)
TYPES = {"ℕ": "nat", "Nat": "nat", "ℤ": "int", "Int": "int"}
ASCII = {"->": "→", "<->": "↔", "<=": "≤", ">=": "≥", "!=": "≠"}
RELATIONS = {"=", "≠", "<", "≤", ">", "≥", "∣"}
# name: (arity, argument type (None: from the arguments), result type ("prop", or None: the
# argument type)). `p.Prime` and `n.factorial` resolve through the method names.
FUNCTIONS = {
    "Nat.Prime": (1, "nat", "prop"),
    "Prime": (1, None, "prop"),
    "Even": (1, None, "prop"),
    "Odd": (1, None, "prop"),
    "Nat.gcd": (2, "nat", "nat"),
    "Int.gcd": (2, "int", "nat"),
    "gcd": (2, None, None),
    "Nat.lcm": (2, "nat", "nat"),
    "lcm": (2, None, None),
    "Nat.factorial": (1, "nat", "nat"),
    "Nat.sqrt": (1, "nat", "nat"),
    "Int.natAbs": (1, "int", "nat"),
    "min": (2, None, None),
    "max": (2, None, None),
}
METHODS = {"Prime": "Nat.Prime", "factorial": "Nat.factorial", "natAbs": "Int.natAbs"}


class Parser:
    def __init__(self, text: str) -> None:
        self.tokens: list[str] = []
        pos, text = 0, text.strip()
        while pos < len(text):
            match = TOKEN.match(text, pos)
            if not match or match.end() == pos:
                raise Unsupported(f"token at {text[pos : pos + 12]!r}")
            token = next(g for g in match.groups() if g is not None)
            self.tokens.append(ASCII.get(token, token))
            pos = match.end()
        self.i = 0

    def peek(self) -> str | None:
        return self.tokens[self.i] if self.i < len(self.tokens) else None

    def take(self, expected: str | None = None) -> str:
        token = self.peek()
        if token is None or (expected is not None and token != expected):
            raise Unsupported(f"expected {expected!r}, got {token!r}")
        self.i += 1
        return token

    def parse(self) -> tuple:
        node = self.expr()
        if self.peek() is not None:
            raise Unsupported(f"trailing {self.peek()!r}")
        return node

    def expr(self) -> tuple:
        left = self.imp()
        if self.peek() == "↔":
            self.take()
            return ("logic", "↔", left, self.imp())
        return left

    def imp(self) -> tuple:
        left = self.disj()
        if self.peek() == "→":
            self.take()
            return ("logic", "→", left, self.imp())
        return left

    def disj(self) -> tuple:
        left = self.conj()
        if self.peek() == "∨":
            self.take()
            return ("logic", "∨", left, self.disj())
        return left

    def conj(self) -> tuple:
        left = self.neg()
        if self.peek() == "∧":
            self.take()
            return ("logic", "∧", left, self.conj())
        return left

    def neg(self) -> tuple:
        if self.peek() == "¬":
            self.take()
            return ("not", self.neg())
        if self.peek() in ("∀", "∃"):
            return self.quant()
        left = self.arith()
        if self.peek() in RELATIONS:
            op = self.take()
            return ("rel", op, left, self.arith())
        return left

    def quant(self) -> tuple:
        q = self.take()
        binders: list[tuple[str, str | None, tuple | None]] = []
        while self.peek() != ",":
            if self.peek() == "(":
                self.take()
                names = self.names()
                self.take(":")
                kind = self.type_()
                self.take(")")
                binders += [(n, kind, None) for n in names]
                continue
            names = self.names()
            if self.peek() == ":":
                self.take()
                kind = self.type_()
                binders += [(n, kind, None) for n in names]
            elif self.peek() in RELATIONS or self.peek() == "∈":
                if len(names) != 1:
                    raise Unsupported("binder predicate on several names")
                op = self.take()
                bound = self.finset() if op == "∈" else self.arith()
                binders.append((names[0], None, (op, bound)))
            else:
                raise Unsupported("binder without a type")
        self.take(",")
        return ("quant", q, binders, self.expr())

    def finset(self) -> tuple:
        name = self.take()
        if name not in ("Finset.range", "Finset.Icc", "Finset.Ico"):
            raise Unsupported(f"membership in {name}")
        args = [self.atom()] if name == "Finset.range" else [self.atom(), self.atom()]
        return ("finset", name, args)

    def names(self) -> list[str]:
        names = []
        while (token := self.peek()) and re.fullmatch(r"[A-Za-z_][\w'₀-₉]*", token):
            names.append(self.take())
        if not names:
            raise Unsupported(f"binder name expected, got {self.peek()!r}")
        return names

    def type_(self) -> str:
        token = self.take()
        if token not in TYPES:
            raise Unsupported(f"type {token}")
        return TYPES[token]

    def arith(self) -> tuple:
        node = self.term()
        while self.peek() in ("+", "-"):
            op = self.take()
            node = ("bin", op, node, self.term())
        return node

    def term(self) -> tuple:
        node = self.unary()
        while self.peek() in ("*", "/", "%"):
            op = self.take()
            node = ("bin", op, node, self.unary())
        return node

    def unary(self) -> tuple:
        if self.peek() == "-":
            self.take()
            return ("neg", self.unary())
        base = self.postfix()
        if self.peek() == "^":
            self.take()
            return ("pow", base, self.unary())
        return base

    def postfix(self) -> tuple:
        node = self.app()
        while self.peek() == "!":
            self.take()
            node = ("app", "Nat.factorial", [node])
        return node

    def app(self) -> tuple:
        token = self.peek()
        if token in FUNCTIONS:
            self.take()
            return ("app", token, [self.atom() for _ in range(FUNCTIONS[token][0])])
        return self.atom()

    def atom(self) -> tuple:
        token = self.take()
        if token.isdigit():
            return ("num", int(token))
        if token in ("True", "False"):
            return ("const", token == "True")
        if token == "↑":
            return ("cast", None, self.atom())
        if token == "|":
            inner = self.arith()
            self.take("|")
            return ("abs", inner)
        if token == "(":
            inner = self.expr()
            if self.peek() == ":":
                self.take()
                inner = ("cast", self.type_(), inner)
            self.take(")")
            return inner
        if re.fullmatch(r"[A-Za-z_][\w'₀-₉]*", token):
            return ("var", token)
        head, _, method = token.rpartition(".")
        if method in METHODS and re.fullmatch(r"[A-Za-z_][\w'₀-₉]*", head):
            return ("app", METHODS[method], [("var", head)])
        raise Unsupported(f"identifier {token}")


# --- typing (Lean's binop% rule: a tree of + - * / % and a relation is computed in ℤ when
# any leaf or the ascribed type is ℤ, else in ℕ with truncated subtraction) -------------


def _leaves(node: tuple, env: dict[str, str]) -> set[str]:
    kind = node[0]
    if kind == "bin":
        return _leaves(node[2], env) | _leaves(node[3], env)
    if kind == "neg":
        return {"int"} | _leaves(node[1], env)
    if kind == "pow":
        return _leaves(node[1], env)
    if kind == "var":
        if node[1] not in env:
            raise Unsupported(f"free name {node[1]}")
        return {env[node[1]]}
    if kind == "cast":
        return {node[1]} if node[1] else set()
    if kind == "abs":
        return {_tree_type(node[1], env)}
    if kind == "app":
        _, arg_type, result = FUNCTIONS[node[1]]
        if result == "prop":
            raise Unsupported("a proposition inside arithmetic")
        return {result or _tree_type_of(node[2], env, arg_type)}
    return set()


def _tree_type(node: tuple, env: dict[str, str], expected: str | None = None) -> str:
    return "int" if expected == "int" or "int" in _leaves(node, env) else "nat"


def _tree_type_of(args: list[tuple], env: dict[str, str], expected: str | None) -> str:
    if expected:
        return expected
    return "int" if any("int" in _leaves(a, env) for a in args) else "nat"


# --- Python evaluation --------------------------------------------------------------------

POW_BITS = 1 << 16


def _pow(a: int, b: int) -> int:
    if b < 0 or (abs(a) > 1 and b * max(1, abs(a).bit_length()) > POW_BITS):
        raise Unsupported("power too large")
    return a**b


def _div(a: int, b: int) -> int:  # Lean: x / 0 = 0, ℤ division is Euclidean
    if b == 0:
        return 0
    return a // b if b > 0 else -(a // -b)


def _mod(a: int, b: int) -> int:
    return a if b == 0 else a - b * _div(a, b)


def _prime(n: int) -> bool:
    n = abs(n)
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    if n >= 3317044064679887385961981:
        raise Unsupported("prime test range")
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _factorial(n: int) -> int:
    if n > 2000:
        raise Unsupported("factorial too large")
    return math.factorial(n)


HELPERS: dict[str, Any] = {
    "_pow": _pow,
    "_div": _div,
    "_mod": _mod,
    "_prime": _prime,
    "_fact": _factorial,
    "_gcd": math.gcd,
    "_lcm": math.lcm,
    "_sqrt": math.isqrt,
    "_abs": abs,
    "_min": min,
    "_max": max,
    "_all": all,
    "_any": any,
    "_range": range,
}
CALLS = {
    "Nat.Prime": "_prime",
    "Prime": "_prime",
    "Nat.gcd": "_gcd",
    "Int.gcd": "_gcd",
    "gcd": "_gcd",
    "Nat.lcm": "_lcm",
    "lcm": "_lcm",
    "Nat.factorial": "_fact",
    "Nat.sqrt": "_sqrt",
    "Int.natAbs": "_abs",
    "min": "_min",
    "max": "_max",
}


class Python:
    """Python source for a typed tree; names map to v0, v1, ... (nothing else is emitted)."""

    def __init__(self) -> None:
        self.names: dict[str, str] = {}

    def bind(self, name: str) -> str:
        self.names[name] = f"v{len(self.names)}"
        return self.names[name]

    def prop(self, node: tuple, env: dict[str, str]) -> str:
        kind = node[0]
        if kind == "const":
            return str(node[1])
        if kind == "not":
            return f"(not {self.prop(node[1], env)})"
        if kind == "logic":
            a, b = self.prop(node[2], env), self.prop(node[3], env)
            return {
                "∧": f"({a} and {b})",
                "∨": f"({a} or {b})",
                "→": f"((not {a}) or {b})",
                "↔": f"({a} == {b})",
            }[node[1]]
        if kind == "rel":
            t = _tree_type(("bin", "+", node[2], node[3]), env)
            a, b = self.num(node[2], env, t), self.num(node[3], env, t)
            if node[1] == "∣":
                return f"(({b}) == 0 if ({a}) == 0 else ({b}) % ({a}) == 0)"
            return f"({a} {({'=': '==', '≠': '!='}).get(node[1], node[1])} {b})".replace(
                "≤", "<="
            ).replace("≥", ">=")
        if kind == "app" and FUNCTIONS[node[1]][2] == "prop":
            arg_type = FUNCTIONS[node[1]][1] or _tree_type(node[2][0], env)
            arg = self.num(node[2][0], env, _tree_type(node[2][0], env, arg_type))
            if node[1] == "Even":
                return f"(({arg}) % 2 == 0)"
            if node[1] == "Odd":
                return f"(({arg}) % 2 == 1)"
            return f"_prime({arg})"
        if kind == "quant":
            return self.bounded(node, env)
        raise Unsupported(f"{kind} is not a proposition")

    def bounded(self, node: tuple, env: dict[str, str]) -> str:
        """Inner quantifiers only over finite ranges: `∀ d < n`, `∃ k ≤ m`, `∈ Finset.range`."""
        _, q, binders, body = node
        env = dict(env)
        ranges = []
        for name, kind, pred in binders:
            if pred is None or pred[0] not in ("<", "≤", "∈"):
                raise Unsupported("unbounded inner quantifier")
            env[name] = kind or "nat"
            if env[name] != "nat":
                raise Unsupported("bounded quantifier over ℤ")
            if pred[0] == "∈":
                _, fs, args = pred[1]
                bounds = [self.num(a, env, "nat") for a in args]
                low, high = ("0", bounds[0]) if fs == "Finset.range" else tuple(bounds)
                high = f"({high}) + 1" if fs == "Finset.Icc" else high
            else:
                low, high = "0", self.num(pred[1], env, "nat")
                high = f"({high}) + 1" if pred[0] == "≤" else high
            ranges.append((self.bind(name), low, high))
        inner = self.prop(body, env)
        loops = " ".join(f"for {v} in _range({lo}, {hi})" for v, lo, hi in ranges)
        return f"_{'all' if q == '∀' else 'any'}({inner} {loops})"

    def num(self, node: tuple, env: dict[str, str], t: str) -> str:
        kind = node[0]
        if kind == "num":
            return str(node[1])
        if kind == "var":
            return self.names[node[1]]
        if kind == "neg":
            return f"(-{self.num(node[1], env, t)})"
        if kind == "bin":
            a, b = self.num(node[2], env, t), self.num(node[3], env, t)
            op = node[1]
            if op == "-" and t == "nat":
                return f"_max({a} - {b}, 0)"
            if op == "/":
                return f"_div({a}, {b})"
            if op == "%":
                return f"_mod({a}, {b})"
            return f"({a} {op} {b})"
        if kind == "pow":
            exponent = self.num(node[2], env, _tree_type(node[2], env, "nat"))
            return f"_pow({self.num(node[1], env, t)}, {exponent})"
        if kind == "cast":
            return self.num(node[2], env, _tree_type(node[2], env, node[1]))
        if kind == "abs":
            return f"_abs({self.num(node[1], env, _tree_type(node[1], env))})"
        if kind == "app":
            _, arg_type, _ = FUNCTIONS[node[1]]
            inner = _tree_type_of(node[2], env, arg_type)
            args = ", ".join(self.num(a, env, _tree_type(a, env, inner)) for a in node[2])
            return f"{CALLS[node[1]]}({args})"
        raise Unsupported(f"{kind} is not a number")


def split(node: tuple) -> tuple[str | None, list[tuple[str, str]], tuple]:
    """Leading quantifier block: (∀/∃/None, [(name, type)], body with binder predicates
    turned into hypotheses (∀) or conjuncts (∃)). Nested blocks of the same kind merge."""
    q, binders, body = None, [], node
    while body[0] == "quant" and q in (None, body[1]):
        q = body[1]
        preds = []
        for name, kind, pred in body[2]:
            if pred is not None:
                if pred[0] == "∈":
                    raise Unsupported("membership binder at the top")
                kind = kind or "nat"
                preds.append(("rel", pred[0], ("var", name), pred[1]))
            binders.append((name, kind))
        body = body[3]
        for pred in reversed(preds):
            body = ("logic", "→" if q == "∀" else "∧", pred, body)
    return q, [(n, k or "nat") for n, k in binders], body


def translate(text: str) -> dict[str, Any]:
    """{quantifier, variables, python (a `lambda v0, …: bool` source)} for the statement."""
    q, binders, body = split(Parser(text).parse())
    env = dict(binders)
    py = Python()
    args = [py.bind(name) for name, _ in binders]
    source = f"lambda {', '.join(args)}: {py.prop(body, env)}"
    return {"quantifier": q, "variables": binders, "python": source, "tree": body}


def _points(variables: list[tuple[str, str]], budget: int) -> list[tuple[int, ...]]:
    side = max(2, int(budget ** (1 / max(1, len(variables)))))
    ranges = [
        range(side) if kind == "nat" else range(-(side // 2), side // 2 + 1)
        for _, kind in variables
    ]
    points = list(itertools.product(*ranges))
    points.sort(key=lambda p: (max(map(abs, p), default=0), sum(map(abs, p))))
    return points


def brute_force(t: dict[str, Any], seconds: float, budget: int) -> dict[str, Any]:
    """Smallest point where a ∀ statement fails (or an ∃ statement holds)."""
    if not t["variables"]:
        return {"outcome": "no variables"}
    check = eval(t["python"], {"__builtins__": {}, **HELPERS})  # our own generated source
    wanted = t["quantifier"] == "∃"
    deadline = time.monotonic() + seconds
    points = _points(t["variables"], budget)
    skipped = 0
    for done, point in enumerate(points):
        if done % 1000 == 0 and time.monotonic() > deadline:
            return {"outcome": "timed_out", "evaluated": done, "skipped": skipped}
        try:
            value = check(*point)
        except (Unsupported, ValueError, ZeroDivisionError, OverflowError):
            skipped += 1
            continue
        if bool(value) == wanted:
            return {"outcome": "found", "values": list(point), "evaluated": done + 1}
    return {
        "outcome": "none in range",
        "evaluated": len(points),
        "skipped": skipped,
        "max_abs": max((max(map(abs, p), default=0) for p in points), default=0),
    }


# --- z3 -------------------------------------------------------------------------------------


def smt(t: dict[str, Any], seconds: float) -> dict[str, Any]:
    if not t["quantifier"]:
        return {"outcome": "no quantifier"}
    import z3  # type: ignore[import-not-found]

    consts = {name: z3.Int(name) for name, _ in t["variables"]}
    env = dict(t["variables"])
    solver = z3.Solver()
    solver.set("timeout", int(seconds * 1000))
    for name, kind in t["variables"]:
        if kind == "nat":
            solver.add(consts[name] >= 0)
    body = _z3_prop(z3, t["tree"], env, consts)
    solver.add(z3.Not(body) if t["quantifier"] == "∀" else body)
    verdict = solver.check()
    if verdict == z3.sat:
        model = solver.model()
        values = [model.eval(consts[n], model_completion=True).as_long() for n, _ in t["variables"]]
        return {"outcome": "found", "values": values}
    if verdict == z3.unsat:
        hint = "valid" if t["quantifier"] == "∀" else "no witness exists"
        return {"outcome": hint, "note": "z3 on the translation: a hint, not a proof"}
    return {"outcome": "unknown", "reason": solver.reason_unknown()}


def _z3_prop(z3: Any, node: tuple, env: dict[str, str], c: dict[str, Any]) -> Any:
    kind = node[0]
    if kind == "const":
        return z3.BoolVal(node[1])
    if kind == "not":
        return z3.Not(_z3_prop(z3, node[1], env, c))
    if kind == "logic":
        a, b = _z3_prop(z3, node[2], env, c), _z3_prop(z3, node[3], env, c)
        return {"∧": z3.And, "∨": z3.Or, "→": z3.Implies, "↔": lambda x, y: x == y}[node[1]](a, b)
    if kind == "rel":
        t = _tree_type(("bin", "+", node[2], node[3]), env)
        a, b = _z3_num(z3, node[2], env, c, t), _z3_num(z3, node[3], env, c, t)
        ops = {
            "=": a == b,
            "≠": a != b,
            "<": a < b,
            "≤": a <= b,
            ">": a > b,
            "≥": a >= b,
        }
        return ops.get(node[1], z3.If(a == 0, b == 0, b % a == 0))
    if kind == "app" and node[1] in ("Even", "Odd"):
        arg = _z3_num(z3, node[2][0], env, c, _tree_type(node[2][0], env))
        return arg % 2 == (0 if node[1] == "Even" else 1)
    if kind == "quant":
        q, binders, body = node[1], node[2], node[3]
        env, c = dict(env), dict(c)
        guards = []
        for name, kind_, pred in binders:
            env[name] = kind_ or "nat"
            c[name] = z3.Int(f"{name}_{id(node)}")
            if env[name] == "nat":
                guards.append(c[name] >= 0)
            if pred is not None:
                if pred[0] == "∈":
                    raise Unsupported("Finset membership in z3")
                guards.append(_z3_prop(z3, ("rel", pred[0], ("var", name), pred[1]), env, c))
        inner = _z3_prop(z3, body, env, c)
        bound = [c[name] for name, _, _ in binders]
        if q == "∀":
            return z3.ForAll(bound, z3.Implies(z3.And(*guards), inner) if guards else inner)
        return z3.Exists(bound, z3.And(*guards, inner))
    raise Unsupported(f"{kind} in z3")


def _z3_num(z3: Any, node: tuple, env: dict[str, str], c: dict[str, Any], t: str) -> Any:
    kind = node[0]
    if kind == "num":
        return z3.IntVal(node[1])
    if kind == "var":
        return c[node[1]]
    if kind == "neg":
        return -_z3_num(z3, node[1], env, c, t)
    if kind == "bin":
        a, b = _z3_num(z3, node[2], env, c, t), _z3_num(z3, node[3], env, c, t)
        if node[1] == "-":
            return z3.If(a >= b, a - b, 0) if t == "nat" else a - b
        if node[1] == "/":
            return z3.If(b == 0, 0, a / b)  # z3 integer division is Euclidean, as Lean's
        if node[1] == "%":
            return z3.If(b == 0, a, a % b)
        return a + b if node[1] == "+" else a * b
    if kind == "pow" and node[2][0] == "num" and node[2][1] <= 32:
        base = _z3_num(z3, node[1], env, c, t)
        return math.prod([base] * node[2][1]) if node[2][1] else z3.IntVal(1)
    if kind == "cast":
        return _z3_num(z3, node[2], env, c, _tree_type(node[2], env, node[1]))
    if kind == "abs" or (kind == "app" and node[1] == "Int.natAbs"):
        arg: Any = node[1] if kind == "abs" else node[2][0]
        x = _z3_num(z3, arg, env, c, _tree_type(arg, env, None if kind == "abs" else "int"))
        return z3.If(x >= 0, x, -x)
    if kind == "app" and node[1] in ("min", "max"):
        inner = _tree_type_of(node[2], env, None)
        a, b = (_z3_num(z3, x, env, c, inner) for x in node[2])
        return z3.If(a <= b, a, b) if node[1] == "min" else z3.If(a >= b, a, b)
    raise Unsupported(f"{kind} {node[1] if len(node) > 1 else ''} in z3")


# --- the pass ---------------------------------------------------------------------------------


def _settings_sha() -> str:
    return sha256(json.dumps(CHEAP_PASS, sort_keys=True))[:16]


def _log(
    problem: str,
    round_: int | None,
    goal: dict[str, Any],
    stage: str,
    outcome: str,
    detail: dict[str, Any],
) -> None:
    with board.connect() as db:
        db.execute(
            "INSERT INTO cheap_pass (problem, round, goal_id, stmt_hash, settings_sha, stage,"
            " outcome, detail, created_at) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (
                problem,
                round_,
                goal["id"],
                goal["stmt_hash"],
                _settings_sha(),
                stage,
                outcome,
                json.dumps(detail, ensure_ascii=False, default=str),
                time.time(),
            ),
        )


def _seen(problem: str, goal: dict[str, Any]) -> bool:
    return bool(
        board.connect()
        .execute(
            "SELECT 1 FROM cheap_pass WHERE problem = ? AND stmt_hash = ? AND settings_sha = ?"
            " AND stage = 'done'",
            (problem, goal["stmt_hash"], _settings_sha()),
        )
        .fetchone()
    )


def _lean(kind: str, problem: str, goal: dict[str, Any], proof: str, timeout: int) -> dict:
    """`goal_close`/`goal_refute` through the lean server's checked path (REPL, replay)."""
    from . import lean_server

    tool = lean_server.goal_close if kind == "close" else lean_server.goal_refute
    try:
        result = tool(problem, goal["id"], proof, timeout_s=timeout)
    except ValueError as e:  # the goal changed meanwhile
        return {"done": False, "reason": str(e)}
    key = "closed" if kind == "close" else "refuted"
    out: dict[str, Any] = {"done": goal["id"] in result.get(key, [])}
    if not out["done"]:
        out["reason"] = str(result.get("reason", ""))[:300]
    return out


def _hit(
    problem: str,
    goal: dict[str, Any],
    t: dict[str, Any],
    values: list[int],
    root: bool,
    timeout: int,
) -> dict[str, Any]:
    literals = [audit.lean_value(v) or "0" for v in values]
    if t["quantifier"] == "∀":
        return _lean("refute", problem, goal, audit.refute_proof(literals, root), timeout)
    return _lean("close", problem, goal, audit.exists_proof(literals, root), timeout)


def _goal(
    problem: str, c: dict[str, Any], goal: dict[str, Any], round_: int | None, deadline: float
) -> list[dict[str, Any]]:
    cfg = CHEAP_PASS
    root = goal["lean_statement"].strip() == "Claim"
    timeout = int(cfg["tactic_timeout_s"])
    results: list[dict[str, Any]] = []

    def note(stage: str, outcome: str, **detail: Any) -> None:
        results.append({"stage": stage, "outcome": outcome, **detail})
        _log(problem, round_, goal, stage, outcome, detail)

    tried = []
    for tactic in cfg["tactics"]:
        if time.monotonic() > deadline:
            note("sweep", "budget used up", tried=tried)
            return results
        tried.append(tactic)
        proof = f"by\n  unfold Claim\n  {tactic}" if root else f"by\n  {tactic}"
        if _lean("close", problem, goal, proof, timeout)["done"]:
            note("sweep", "closed", tactic=tactic)
            return results
    note("sweep", "none closed it", tried=tried, timeout_s=timeout)
    try:
        t = translate(c["claim"] if root else goal["lean_statement"])
    except (Unsupported, RecursionError, KeyError) as e:
        t = None
        note("translate", "not translatable", reason=str(e)[:200])
    if t and cfg["smt"] and time.monotonic() < deadline:
        if importlib.util.find_spec("z3") is None:
            note("smt", "skipped", reason="z3 not installed (pip install z3-solver)")
        else:
            found: dict[str, Any]
            try:
                found = smt(t, min(float(cfg["smt_timeout_s"]), deadline - time.monotonic()))
            except (Unsupported, RecursionError) as e:
                found = {"outcome": "not translatable", "reason": str(e)[:200]}
            if found["outcome"] == "found":
                found["lean"] = _hit(problem, goal, t, found["values"], root, timeout)
            note("smt", found.pop("outcome"), **found)
            if found.get("lean", {}).get("done"):
                return results
    if t and cfg["brute_force"] and time.monotonic() < deadline:
        seconds = min(float(cfg["brute_force_s"]), deadline - time.monotonic())
        found = brute_force(t, seconds, int(cfg["brute_force_points"]))
        if found["outcome"] == "found":
            found["lean"] = _hit(problem, goal, t, found["values"], root, timeout)
        note("brute_force", found.pop("outcome"), **found)
        if found.get("lean", {}).get("done"):
            return results
    if root and c["predicate"] and cfg["brute_force"] and time.monotonic() < deadline:
        from .triage import search

        found = search(c, min(float(cfg["brute_force_s"]), deadline - time.monotonic()))
        witness = found.get("witness")
        if witness and found.get("replay", {}).get("replayed"):
            values = [audit.lean_value(witness[v["name"]]) for v in c["variables"]]
            if None not in values:
                proof = audit.refute_proof([v for v in values if v], True)
                found["lean"] = _lean("refute", problem, goal, proof, timeout)
        outcome = "found" if witness else str(found.get("skipped") or "none in range")
        note("predicate", outcome, **{k: v for k, v in found.items() if k != "skipped"})
    if time.monotonic() < deadline:
        _log(problem, round_, goal, "done", "finished", {})
    return results


def run(problem: str, round_: int | None = None) -> dict[str, Any]:
    """The pass over the open leaves; one JSON-able summary for the runner."""
    from .goals_cli import latest_verdict

    started = time.monotonic()
    cfg = CHEAP_PASS
    if not cfg["enabled"]:
        return {"skipped": "disabled ([lemmata.cheap_pass] enabled = false)"}
    c = verdict_server._challenge(problem)
    if latest_verdict(problem):
        return {"skipped": "an accepted verdict exists"}
    board.ensure_root(problem, c["title"])
    deadline = started + float(cfg["budget_s"])
    goals: list[dict[str, Any]] = []
    for goal_id in board.goal_tree(problem)["open_leaf_ids"][: int(cfg["max_goals"])]:
        if time.monotonic() > deadline:
            break
        goal = board.live_goal(problem, goal_id)
        if goal["status"] != "open" or _seen(problem, goal):
            continue
        goals.append({"goal_id": goal_id, "results": _goal(problem, c, goal, round_, deadline)})
    summary: dict[str, Any] = {"round": round_, "goals": goals}
    root = board.root_goal(problem)
    if root and root["status"] in ("closed", "refuted"):
        verdict = "PROVED" if root["status"] == "closed" else "DISPROVED"
        result = verdict_server.submit_verdict(problem, verdict, use_goal_certificate=True)
        summary["verdict"] = {k: result.get(k) for k in ("accepted", "verdict", "reason", "checks")}
    summary["seconds"] = round(time.monotonic() - started, 1)
    return summary


def prompt_lines(problem: str, round_: int) -> list[str]:
    """What the pass before round `round_` did, one line per goal, for the round prompt."""
    rows = board.connect().execute(
        "SELECT goal_id, stage, outcome, detail FROM cheap_pass WHERE problem = ? AND round = ?"
        " AND stage != 'done' ORDER BY id",
        (problem, round_),
    )
    per_goal: dict[int, list[str]] = {}
    for r in rows:
        detail = json.loads(r["detail"])
        text = f"{r['stage']} {r['outcome']}"
        if detail.get("tactic"):
            text += f" by `{detail['tactic']}`"
        if detail.get("values") is not None:
            checked = detail.get("lean", {}).get("done")
            text += f" at {detail['values']} ({'' if checked else 'not '}Lean-checked)"
        if r["stage"] == "brute_force" and detail.get("max_abs") is not None:
            text += f" (|values| ≤ {detail['max_abs']})"
        per_goal.setdefault(r["goal_id"], []).append(text)
    return [f"- goal {g}: " + "; ".join(parts) for g, parts in per_goal.items()]
