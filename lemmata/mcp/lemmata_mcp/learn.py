"""`lemmata-mcp learn <challenge> [--explanation FILE] [--run-jsonl FILE] --out FILE`: one
self-contained HTML Learn page (statement, verdict, explanation, goal tree with Lean sources,
Story Mode attempts when there are any, and with --run-jsonl a per-round table of the
runner's telemetry). Operator side.

KaTeX (fonts included) and marked are fetched once from cdnjs at pinned versions, checked
against pinned sha256 digests, cached under ~/.lemmata/state/learn-vendor and inlined, so the
page opens offline. If the fetch fails the page links the CDN instead; without network the
explanation then stays readable as raw Markdown.
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import html
import json
import os
import re
import sqlite3
import sys
import time
from contextlib import closing
from http.client import HTTPException
from pathlib import Path
from typing import Any
from urllib.error import URLError
from urllib.request import Request, urlopen

from . import audit, board, cheap_pass, story, verdict_server
from .common import PACKAGE_DIR, STATE

CDN = "https://cdnjs.cloudflare.com/ajax/libs/"
KATEX = "KaTeX/0.16.9/"
MARKED = "marked/4.3.0/"
# Script and stylesheet digests are pinned; fonts are woff2 data and only reach @font-face.
SCRIPTS = {
    KATEX + "katex.min.js": "dc84b296ec3e884de093158f760fd9d45b6c7abe58b5381557f4e138f46a58ae",
    MARKED + "marked.min.js": "c68075672d976e4777390560baa112194855bd4404b13647da4855aae1f9360c",
}
KATEX_CSS = (
    KATEX + "katex.min.css",
    "505d5f829022bb7b4f24dfee0aa1141cd7bba67afe411d1240335f820960b5c3",
)
VENDOR = STATE / "learn-vendor"
VERDICT_TEXT = {
    "PROVED": ("v-proved", "Proof.", "Proved"),
    "DISPROVED": ("v-disproved", "Disproof.", "Disproved"),
}

STATUS_MARK = {"closed": "∎", "refuted": "⊥", "open": "○", "split": "∧"}
RELATION_TEXT = {
    "case": "case split",
    "reduction": "reduction",
    "restatement": "restatement",
    "strengthening": "strengthening",
}
FLAG_TEXT = {
    "restatement": "restatement: equivalent to its parent, no progress",
    "strengthening": "strengthening: may be harder than its parent",
}


# --- vendored assets ----------------------------------------------------------------------


def _fetch(path: str, digest: str | None = None) -> bytes:
    cached = VENDOR / path
    if cached.exists():
        data = cached.read_bytes()
    else:
        with urlopen(Request(CDN + path, headers={"User-Agent": "lemmata-mcp"}), timeout=30) as r:
            data = r.read()
    if digest and hashlib.sha256(data).hexdigest() != digest:
        cached.unlink(missing_ok=True)
        raise ValueError(f"{path}: sha256 mismatch")
    if not cached.exists():
        cached.parent.mkdir(parents=True, exist_ok=True)
        tmp = cached.with_name(f"{cached.name}.{os.getpid()}.tmp")
        tmp.write_bytes(data)
        os.replace(tmp, cached)
    return data


def _katex_css() -> str:
    """KaTeX's stylesheet with every font as an inline woff2 (woff/ttf fallbacks dropped)."""

    def font(m: re.Match[str]) -> str:
        data = base64.b64encode(_fetch(f"{KATEX}fonts/{m[1]}.woff2")).decode()
        return f'src:url(data:font/woff2;base64,{data}) format("woff2")'

    css = _fetch(*KATEX_CSS).decode()
    return re.sub(r"src:url\(fonts/([\w-]+)\.woff2\)[^;}]*", font, css)


def _assets() -> str:
    try:
        css = _katex_css()
        scripts = [_fetch(path, digest).decode() for path, digest in SCRIPTS.items()]
    except (URLError, OSError, ValueError, HTTPException) as e:
        print(f"lemmata-mcp learn: vendoring failed ({e}); linking the CDN", file=sys.stderr)

        def sri(digest: str) -> str:
            b64 = base64.b64encode(bytes.fromhex(digest)).decode()
            return f'integrity="sha256-{b64}" crossorigin="anonymous"'

        tags = [f'<link rel="stylesheet" href="{CDN}{KATEX_CSS[0]}" {sri(KATEX_CSS[1])}>']
        tags += [f'<script src="{CDN}{p}" {sri(d)}></script>' for p, d in SCRIPTS.items()]
        return "\n".join(tags)
    inline = [f"<style>{css}</style>"]
    inline += [f"<script>{s.replace('</script', '<\\/script')}</script>" for s in scripts]
    return "\n".join(inline)


# --- Lean and tree rendering --------------------------------------------------------------

LEAN_TOKEN = re.compile(
    r"(?P<comment>--[^\n]*|/-.*?-/)"
    r'|(?P<string>"(?:[^"\\\n]|\\.)*")'
    r"|\b(?P<keyword>theorem|lemma|def|abbrev|example|instance|structure|inductive|namespace"
    r"|section|end|open|variable|by|fun|have|show|from|let|in|if|then|else|match|with|at"
    r"|calc|do|where|using|Type|Prop|Sort)\b"
    r"|\b(?P<tactic>intro|intros|exact|refine|apply|simp|simpa|simp_all|omega|decide|rfl"
    r"|rcases|obtain|cases|induction|constructor|use|rw|norm_num|linarith|nlinarith|positivity"
    r"|aesop|tauto|unfold|subst|contradiction|exfalso|trivial|first|done|ring|gcongr|ext)\b"
    r"|(?P<symbol>[∀∃→↔¬∧∨λ⟨⟩←↦≤≥≠∣])",
    re.S,
)


def lean_html(source: str) -> str:
    """Escaped Lean source with a light token highlight (no JS needed)."""
    out, last = [], 0
    for m in LEAN_TOKEN.finditer(source):
        out.append(html.escape(source[last : m.start()]))
        out.append(f'<span class="lk-{m.lastgroup}">{html.escape(m[0])}</span>')
        last = m.end()
    out.append(html.escape(source[last:]))
    return "".join(out)


def _lemma(lemma_id: int | None, label: str) -> str:
    if lemma_id is None:
        return ""
    try:
        row = board.lemma_row(lemma_id)
    except ValueError:
        return f'<p class="cite">{label} lemma {lemma_id} (missing from the whiteboard)</p>'
    head = f"{label} lemma {lemma_id}, <code>{html.escape(row['name'])}</code>"
    source = row["lean_source"] or row["lean_statement"] or row["statement"]
    checks = ""
    if row["status"] == "proved":
        record = audit.summary(board.lemma_checks(lemma_id))
        checks = f'<p class="cite">Checks: {html.escape(record)}</p>'
    return (
        f'<details class="source"><summary>{head}</summary>'
        f'<pre class="lean">{lean_html(source.strip())}</pre>{checks}</details>'
    )


def _goal(node: dict[str, Any], full: dict[int, str], depth: int = 0) -> str:
    status = node["status"]
    tags = []
    split = node.get("split")
    if split:
        tags.append(
            f'<span class="tag rel-{split["relation"]}">'
            f"{RELATION_TEXT.get(split['relation'], split['relation'])}"
            f" into {len(split['children'])}</span>"
        )
    if node.get("flag"):
        tags.append(f'<span class="tag flag">{html.escape(node["flag"])}</span>')
    informal = html.escape(node["informal"] or "(no informal text)")
    parts = [
        f'<details class="goal st-{status}"{" open" if depth < 3 else ""}>',
        f'<summary><span class="mark" title="{status}">{STATUS_MARK.get(status, "?")}</span>'
        f'<span class="gid">Goal {node["id"]}</span>'
        f'<span class="line"><span class="informal tex">{informal}</span>{"".join(tags)}</span>'
        "</summary>",
        '<div class="goal-body">',
        f'<pre class="lean statement">{lean_html(full.get(node["id"], node["statement"]))}</pre>',
    ]
    if node.get("flag"):
        parts.append(f'<p class="flag-note">{FLAG_TEXT.get(node["flag"], node["flag"])}</p>')
    if status in ("closed", "refuted") and node.get("lemma_id"):
        parts.append(_lemma(node["lemma_id"], "Closed by" if status == "closed" else "Refuted by"))
    if split:
        parts.append(_lemma(split["lemma_id"], "Split justified by"))
        weak = [i for i in split["weaken_lemma_ids"] if i is not None]
        if weak:
            ids = ", ".join(str(i) for i in weak)
            parts.append(f'<p class="cite">Each case implied by the goal: lemmas {ids}</p>')
    if node.get("dead_splits"):
        ids = ", ".join(str(i) for i in node["dead_splits"])
        parts.append(f'<p class="cite">Abandoned splits (a case was refuted): {ids}</p>')
    if split and split["children"]:
        parts.append('<div class="children">')
        parts += [_goal(child, full, depth + 1) for child in split["children"]]
        parts.append("</div>")
    parts.append("</div></details>")
    return "\n".join(parts)


# --- rounds table (F.2) ---------------------------------------------------------------------

# Automation tools whose use the table counts, unused ones included.
AUTOMATION = ("lean.portfolio", "lean.repair", "lean.step", "lean.batch_check", "lean_lsp.*")
NA = '<span class="na">unavailable</span>'


def _num(value: Any, digits: int = 0) -> str:
    if value is None:
        return NA
    if isinstance(value, float):
        return html.escape(f"{value:,.{digits}f}")
    return html.escape(f"{value:,}" if isinstance(value, int) else str(value))


def rounds_table(path: Path, problem: str) -> str:
    """One escaped row per round attempt of `problem` from a runner run.jsonl. Final records,
    other challenges' records and malformed lines are skipped; fields an older runner did not
    write show as unavailable."""
    rows = []
    for raw in path.read_text(encoding="utf-8", errors="replace").splitlines():
        try:
            rec = json.loads(raw)
        except json.JSONDecodeError:
            continue
        if not isinstance(rec, dict) or "final" in rec or not isinstance(rec.get("round"), int):
            continue
        if rec.get("challenge_id") not in (None, problem):
            continue
        rows.append(rec)
    if not rows:
        return '<p class="empty">No round records for this challenge.</p>'
    attempts: dict[int, int] = {}
    body = []
    for rec in rows:
        attempts[rec["round"]] = attempts.get(rec["round"], 0) + 1
        stats = rec.get("stats") if isinstance(rec.get("stats"), dict) else {}
        tokens = rec.get("tokens") if isinstance(rec.get("tokens"), dict) else {}
        by_tool = (
            stats.get("calls_by_tool") if isinstance(stats.get("calls_by_tool"), dict) else None
        )
        calls = sum(v.get("completed", 0) for v in by_tool.values()) if by_tool else None
        errors = stats.get("error_classes")
        error_text = (
            ", ".join(f"{html.escape(str(k))} {html.escape(str(v))}" for k, v in errors.items())
            or "none"
            if isinstance(errors, dict)
            else NA
        )
        if by_tool is None:
            auto = NA
        else:
            counts = []
            for tool in AUTOMATION:
                if tool.endswith(".*"):
                    n = sum(
                        v.get("started", 0) for k, v in by_tool.items() if k.startswith(tool[:-1])
                    )
                else:
                    n = by_tool.get(tool, {}).get("started", 0)
                label = "lean_lsp" if tool == "lean_lsp.*" else tool.split(".", 1)[-1]
                counts.append(f"{html.escape(label)} {n}")
            auto = " · ".join(counts)
        stall = stats.get("stall") if isinstance(stats.get("stall"), dict) else {}
        snapshot = rec.get("snapshot") if isinstance(rec.get("snapshot"), dict) else {}
        progress = snapshot.get("progress")
        cells = [
            _num(rec["round"]),
            _num(attempts[rec["round"]]),
            html.escape(str(rec.get("session_mode") or "")) or NA,
            _num(calls),
            error_text,
            _num(stats.get("lean_tool_seconds"), 1),
            _num(stats.get("wall_seconds"), 0),
            _num(stats.get("unobserved_seconds"), 0),
            _num(tokens.get("input_tokens")),
            _num(tokens.get("cached_input_tokens")),
            _num(tokens.get("output_tokens")),
            NA if progress is None else ("yes" if progress else "no"),
            NA if not stall else ("stalled" if stall.get("stalled") else "no"),
            auto,
        ]
        body.append("<tr>" + "".join(f"<td>{c}</td>" for c in cells) + "</tr>")
    head = [
        "Round", "Attempt", "Session", "Calls", "Errors", "Lean s", "Wall s", "Unobserved s",
        "Input tok", "Cached tok", "Output tok", "Progress", "Stall", "Automation calls",
    ]  # fmt: skip
    return (
        '<div class="rounds-wrap"><table class="rounds"><thead><tr>'
        + "".join(f"<th>{h}</th>" for h in head)
        + "</tr></thead><tbody>"
        + "".join(body)
        + "</tbody></table></div>"
        '<p class="cite">Times are runner-observed (sampled every 100 ms); unobserved time '
        "includes model generation, scheduling and I/O and is not pure model time.</p>"
    )


# --- Story Mode -----------------------------------------------------------------------------

STORY_STATUS = {
    "active": "in progress",
    "bridged": "bridged to the goal tree",
    "abandoned": "abandoned",
    "superseded": "superseded by other work",
}
STEP_MARK = {"ok": "∎", "failed": "✗", "lost": "?", "pending": "○"}


def _text(value: Any) -> str:
    return html.escape(" ".join(str(value or "").split()))


def _evidence(check: dict[str, Any]) -> str:
    """The source verified in the same board snapshot as the checked count."""
    deps = ", ".join(str(d) for d in check["deps"]) or "none"
    return (
        f'<details class="source"><summary>Checked as lemma {_text(check["lemma_id"])}, '
        f"<code>{_text(check['name'])}</code>, uses {_text(deps)}</summary>"
        f'<pre class="lean">{lean_html(check["source"].strip())}</pre></details>'
    )


def _object(value: Any) -> dict[str, Any]:
    return value if isinstance(value, dict) else {}


def _objects(value: Any) -> list[dict[str, Any]]:
    return [v for v in value if isinstance(v, dict)] if isinstance(value, list) else []


def _tale(action: dict[str, Any]) -> str:
    """The story side of a ledger row: one solution action."""
    out = (
        f'<p><span class="sid">{_text(action.get("id"))}</span> '
        f'<span class="tex">{_text(action.get("action"))}</span></p>'
    )
    if action.get("why"):
        out += f'<p class="why tex">{_text(action["why"])}</p>'
    if action.get("new_assumption"):
        out += f'<p class="assume tex">Assumes {_text(action["new_assumption"])}</p>'
    return out


def _ledger(doc: dict[str, Any], info: dict[str, Any]) -> str:
    """Steps in chain order, each beside the story actions translated into it."""
    actions = {a.get("id"): a for a in _objects(doc.get("solution"))}
    told: dict[Any, list[Any]] = {}
    for t in _objects(doc.get("translation")):
        for sid in t.get("step_ids") or []:
            told.setdefault(sid, []).append(t.get("action_id"))
    checks = _objects(doc.get("checks"))
    gap_id = (info["first_open"] or {}).get("step_id")
    shown: set[Any] = set()
    rows = []
    for step in _objects(doc.get("lemmas")):
        sid = step.get("id")
        tale = ""
        for aid in told.get(sid, []):
            if aid in actions and aid not in shown:
                shown.add(aid)
                tale += _tale(actions[aid])
        mine = [c for c in checks if c.get("step_id") == sid]
        done = next((c for c in mine if c.get("outcome") == "accepted"), None)
        if done:
            mark, evidence = "ok", _evidence(done)
        elif mine:
            mark = "lost" if mine[-1].get("outcome") == "lost" else "failed"
            evidence = f'<p class="diag">{_text(mine[-1].get("diagnostic"))}</p>'
        else:
            mark, evidence = "pending", ""
        gap = sid == gap_id and info["status"] != "bridged"
        kind = ""
        if step.get("bridge"):
            verb = "closes" if step["bridge"] == "close" else "refutes"
            kind = f'<span class="tag">bridge, {verb} goal {info["goal_id"]}</span>'
        rows.append(
            f'<li class="row m-{mark}{" gap" if gap else ""}">'
            f'<div class="tale">{tale}</div><div class="step">'
            + ('<p class="gap-note">First open obligation</p>' if gap else "")
            + f'<p class="step-head"><span class="mark">{STEP_MARK[mark]}</span>'
            f'<span class="sid">{_text(sid)}</span><code>{_text(step.get("name"))}</code>'
            f"{kind}</p>"
            f'<pre class="lean statement">{lean_html(str(step.get("statement") or ""))}</pre>'
            f"{evidence}</div></li>"
        )
    for aid, action in actions.items():
        if aid not in shown:
            rows.append(f'<li class="row"><div class="tale">{_tale(action)}</div></li>')
    return f'<ol class="ledger">{"".join(rows)}</ol>' if rows else ""


def _story_card(doc: dict[str, Any]) -> str:
    info = story.summary(doc)
    status = info["status"]
    parts = [
        f'<article class="story s-{html.escape(status)}">',
        f'<p class="story-head">Story {info["story_no"]} on goal {info["goal_id"]}, '
        f"{STORY_STATUS.get(status, html.escape(status))}. {info['checked']} of "
        f"{info['total']} steps checked.</p>",
    ]
    tale = _object(doc.get("story"))
    if tale.get("setting"):
        parts.append(f'<p class="setting tex">{_text(tale["setting"])}</p>')
    claims = _objects(tale.get("claims"))
    if claims:
        items = "".join(
            f'<li{' class="scenery"' if c.get("scenery") else ""}><span class="sid">'
            f'{_text(c.get("id"))}</span> <span class="tex">{_text(c.get("text"))}</span></li>'
            for c in claims
        )
        parts.append(f'<ul class="claims">{items}</ul>')
    obstacle = _object(doc.get("obstacle"))
    if obstacle.get("text"):
        missing = obstacle.get("missing_implication")
        parts.append(
            '<div class="obstacle"><p><b>Obstacle.</b> '
            f'<span class="tex">{_text(obstacle["text"])}</span></p>'
            + (f'<p class="cite tex">Missing: {_text(missing)}</p>' if missing else "")
            + "</div>"
        )
    parts.append(_ledger(doc, info))
    bridge = _object(doc.get("bridge"))
    if bridge.get("outcome") in ("closed", "refuted"):
        parts.append(
            f'<p class="cite">The goal tool {bridge["outcome"]} goal {info["goal_id"]} with '
            f"lemma {_text(bridge.get('goal_lemma_id'))}; see the proof tree.</p>"
        )
    elif bridge.get("outcome") == "failed":
        parts.append(f'<p class="diag">Bridge refused: {_text(bridge.get("diagnostic"))}</p>')
    dictionary = _objects(doc.get("dictionary"))
    if dictionary:
        rows = "".join(
            f'<tr><td class="sid">{_text(d.get("id"))}</td>'
            f'<td class="tex">{_text(d.get("story"))}</td>'
            f"<td><code>{_text(d.get('math'))}</code></td><td>{_text(d.get('direction'))}</td></tr>"
            for d in dictionary
        )
        parts.append(
            '<details class="source"><summary>Dictionary</summary><div class="dict-wrap">'
            '<table class="dict"><thead><tr><th>Id</th><th>In the story</th>'
            "<th>In the mathematics</th><th>Direction</th></tr></thead>"
            f"<tbody>{rows}</tbody></table></div></details>"
        )
    faith = _object(doc.get("faithfulness"))
    if faith.get("lost_case"):
        tried = faith.get("tried")
        parts.append(
            '<details class="source"><summary>Hard case the story must not lose</summary>'
            f'<p class="tex">{_text(faith["lost_case"])}</p>'
            + (f'<p class="cite tex">Tried: {_text(tried)}</p>' if tried else "")
            + "</details>"
        )
    if doc.get("reason") and status != "active":
        parts.append(f'<p class="cite">Ended: {_text(doc["reason"])}</p>')
    parts.append("</article>")
    return "\n".join(parts)


def stories_html(problem: str) -> str:
    """The Story section body, or "" without stories. The most successful story leads;
    unreadable story data leaves a note and the rest of the page intact."""
    try:
        docs = story.rank(story.stories(problem, sources=True))
        if not docs:
            return ""
        lead, *rest = docs
        out = [_story_card(lead)]
        for doc in rest:
            info = story.summary(doc)
            out.append(
                f'<details class="attempt"><summary>Story {info["story_no"]}, '
                f"{STORY_STATUS.get(info['status'], html.escape(info['status']))}: "
                f"{info['checked']} of {info['total']} steps checked</summary>"
                f"{_story_card(doc)}</details>"
            )
    except (sqlite3.Error, ValueError, KeyError, TypeError, AttributeError) as e:
        return f'<p class="empty">Story data could not be read ({_text(e)}).</p>'
    return (
        '<p class="cite">A story is a way to find lemmas. Only steps marked ∎ are Lean-checked;'
        " the verdict above never depends on a story.</p>" + "\n".join(out)
    )


# --- page ---------------------------------------------------------------------------------


def _verdict(problem: str) -> str:
    with closing(verdict_server.connect()) as db:
        row = db.execute(
            "SELECT verdict, reason FROM submissions WHERE challenge_id = ? AND accepted = 1"
            " ORDER BY verdict IN ('PROVED', 'DISPROVED') DESC, id DESC LIMIT 1",
            (problem,),
        ).fetchone()
    checks = _checks(problem)
    if row is None:
        return '<p class="verdict v-none"><b>Status.</b> No verdict submitted yet.</p>' + checks
    if row["verdict"] not in VERDICT_TEXT:
        return (
            '<p class="verdict v-open"><b>Status.</b> Unresolved: no accepted verdict yet.</p>'
            + checks
        )
    kind, label, word = VERDICT_TEXT[row["verdict"]]
    reason = re.sub(r"`([^`]+)`", r"<code>\1</code>", html.escape(row["reason"]))
    verdict = f'<p class="verdict {kind}"><b>{label}</b> {word}; {reason}. <span>∎</span></p>'
    return verdict + checks


def _checks(problem: str) -> str:
    """Verdict hardening: the check record of the accepted verdict and of the latest refused
    PROVED/DISPROVED (why the challenge stays unresolved), and what each cheap pass did."""
    with closing(verdict_server.connect()) as db:
        rows = db.execute(
            "SELECT verdict, accepted, checks FROM submissions WHERE challenge_id = ?"
            " AND verdict IN ('PROVED', 'DISPROVED') ORDER BY id DESC",
            (problem,),
        ).fetchall()
    shown = [r for r in rows if r["accepted"]][:1] + [r for r in rows if not r["accepted"]][:1]
    items = []
    for r in shown:
        record = json.loads(r["checks"]) if r["checks"] else None
        state = "accepted" if r["accepted"] else "refused"
        items.append(f"<li>{r['verdict']} {state}: {html.escape(audit.summary(record))}</li>")
    with closing(board.connect()) as db:
        rounds = [
            r["round"]
            for r in db.execute(
                "SELECT DISTINCT round FROM cheap_pass WHERE problem = ? AND round IS NOT NULL"
                " ORDER BY round",
                (problem,),
            )
        ]
    for round_ in rounds:
        for line in cheap_pass.prompt_lines(problem, round_):
            items.append(f"<li>Cheap pass before round {round_}: {html.escape(line[2:])}</li>")
    if not items:
        return ""
    return (
        '<details class="source"><summary>Checks: kernel replay, axioms, statement, cheap '
        f'pass</summary><ul class="cite">{"".join(items)}</ul></details>'
    )


def render(problem: str, explanation: str | None, run_jsonl: Path | None = None) -> str:
    c = verdict_server._challenge(problem)
    tree = board.goal_tree(problem)
    with closing(board.connect()) as db:
        full = {
            r["id"]: r["lean_statement"]
            for r in db.execute(
                "SELECT id, lean_statement FROM goals WHERE problem = ?", (problem,)
            )
        }
    stats = tree["stats"]
    stat_items = [
        ("closed", "closed"),
        ("refuted", "refuted"),
        ("open_leaves", "open"),
        ("case_splits", "case splits"),
        ("flagged", "flagged"),
    ]
    stats_html = "".join(
        f'<li class="stat-{key}"><b>{stats[key]}</b> {label}</li>' for key, label in stat_items
    )
    if tree["root"]:
        tree_html = _goal(tree["root"], full)
    else:
        tree_html = '<p class="empty">No goal tree yet. Workers create it with the goal tools.</p>'
    if explanation:
        explain_html = f'<pre class="md md-raw">{html.escape(explanation)}</pre>'
    else:
        explain_html = (
            '<p class="empty">No explanation was written for this run. Generate one with '
            "<code>rounds.cmd -Learn</code> or pass <code>--explanation</code>.</p>"
        )
    template = (PACKAGE_DIR / "learn.html").read_text(encoding="utf-8")
    stories = stories_html(problem)
    fields = {
        "title": html.escape(c["title"]),
        "informal": html.escape(c["informal"]),
        "claim": lean_html(c["claim"].strip()),
        "preamble": (
            '<details class="source preamble"><summary>Frozen preamble</summary>'
            f'<pre class="lean">{lean_html(c["preamble"].strip())}</pre></details>'
            if c["preamble"].strip()
            else ""
        ),
        "verdict": _verdict(problem),
        "stats": stats_html,
        "explanation": explain_html,
        "tree": tree_html,
        "problem": html.escape(problem),
        "generated": time.strftime("%Y-%m-%d %H:%M"),
        "assets": _assets(),
        "story": (
            '<section aria-labelledby="h-story"><h2 id="h-story"><span class="num">3</span>'
            f"Story</h2>{stories}</section>"
            if stories
            else ""
        ),
        "rounds": (
            '<section aria-labelledby="h-rounds"><h2 id="h-rounds"><span class="num">'
            f"{4 if stories else 3}</span>Rounds</h2>{rounds_table(run_jsonl, problem)}</section>"
            if run_jsonl
            else ""
        ),
    }
    # One pass, so substituted text containing `{{...}}` is never expanded again.
    return re.sub(r"\{\{(\w+)\}\}", lambda m: fields[m[1]], template)


def main(argv: list[str]) -> None:
    parser = argparse.ArgumentParser(prog="lemmata-mcp learn", description=__doc__)
    parser.add_argument("problem", help="challenge id")
    parser.add_argument("--explanation", type=Path, help="Markdown explanation (UTF-8)")
    parser.add_argument("--out", type=Path, required=True, help="HTML file to write")
    parser.add_argument("--run-jsonl", type=Path, help="the round runner's <Name>-run.jsonl")
    args = parser.parse_args(argv)
    try:
        text = args.explanation.read_text(encoding="utf-8") if args.explanation else None
        page = render(args.problem, text and text.strip(), args.run_jsonl)
    except (ValueError, OSError) as e:
        sys.exit(f"lemmata-mcp learn: {e}")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_bytes(page.encode("utf-8"))
    print(f"Learn page: {args.out}")
