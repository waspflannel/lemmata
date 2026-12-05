# Verdict hardening plan

One branch (`feat/verdict-hardening`), one PR. Two features.

## Finding that shapes it

On the pinned toolchain (v4.35.0) a `run_cmd` that adds a declaration with
`debug.skipKernelTC` builds with `lake build`, and `#print axioms` then reports
`theorem worse : False` as axiom-free. `leanchecker` (lean4checker, shipped in the toolchain's
`bin/`) replays the module's `.olean` and rejects it. So the warm REPL's `ok` and a build log
are not enough for a lemma; comparator (verdicts) already replays its export.

## 1. Proof checks that cannot be gamed

Where: `common.py` (text rules, config), new `audit.py` (fresh-process replay), call sites in
`lean_server.py` and `verdict_server.py`, records in `board.py` / `verdicts.db`.

- **Text rules** (`common.scan_certificate`, so every certificate, lemma, goal proof and table
  stage gets them): no `macro`/`syntax`/`elab`/`notation`/`infix`/... commands, no
  `instance`/`attribute [instance]`/`local`/`scoped` instances, no `opaque`/`partial`/`unsafe`,
  no `run_cmd`/`run_elab`/`run_meta`/`#eval`/`initialize`, no `@[implemented_by]`/`@[extern]`/
  elaborator attributes, no `set_option debug.*`/`bootstrap.*`/`compiler.*`/`interpreter.*`.
  `native_decide` follows `[lemmata.checks] native_decide` (`reject` default, or `allow`, which
  also permits `Lean.ofReduceBool`/`Lean.trustCompiler` in the axiom audit and comparator).
- **Lemma replay** (`audit.replay`): register_lemma, register_certificate and every goal-tree
  lemma (split, weaken, close, refute, propagation). Fresh Lake project on the read-only
  verification Mathlib; `lake build Solution` under landrun + systemd-run (no network);
  `leanchecker Solution` (kernel replay of the .olean); `Audit.lean` that imports Solution and
  runs `#print axioms` for every declaration plus `example : (pinned) := @name` for each pinned
  statement (goal statements, `lean_statement`). One global flock serializes replays and
  comparator runs (OOM). A goal split replays all its lemmas in one project.
- **Verdicts**: comparator stays the judge (statement match, axioms, kernel replay). Added: the
  frozen challenge id is recomputed from its stored content (statement edits), text rules,
  native policy, and witness DISPROVED now also needs Lean: the server builds `claim_neg` from
  the replayed witness and runs comparator (`witness_needs_lean = true` default).
- **Records**: `lemma_checks` table (board) and a `checks` column on `submissions`. Which checks
  ran, passed, how long, the axioms found, pinned statement hashes. A failed check leaves the
  verdict rejected (the challenge stays UNRESOLVED) with the reason. Learn shows the records.

## 2. Cheap tools before the model

Where: new `cheap_pass.py`, `goals cheap <id> --round N` CLI, `rounds.ps1 -NoCheapPass`.

- Runs before each round's `begin` snapshot, so nothing it does counts toward progress or stall.
- Per open leaf (up to `max_goals`, total `budget_s`), skipping leaves already passed with the
  same settings: tactic sweep through `goal_close` (decide, omega, norm_num, simp, positivity,
  linarith, nlinarith, aesop; per-tactic timeout), z3 when importable (validity hint or a
  counterexample model), Python brute force over small ranges of a translated statement (ℕ/ℤ
  arithmetic, ∀/∃ prefixes, bounded inner quantifiers, Prime/Even/Odd/gcd/factorial), and for the
  root the frozen predicate ladder (triage's search).
- Every hit goes through check 1: witnesses become `goal_refute` (or `goal_close` for ∃) Lean
  proofs; a resolved root is submitted by `use_goal_certificate`, so comparator judges it.
- Results go to a `cheap_pass` board table and into the next round prompt.
- Config `[lemmata.cheap_pass]`; Codex validates the keys (`LemmataToml` fields), the WSL side
  reads the repo's `lemmata.config.toml`.

## Verification

Wheel build, ruff, pyright error count ≤ main (47), PowerShell parse of `rounds.ps1`.
Hand checks of the Lean templates and leanchecker on the WSL toolchain. No test files.
