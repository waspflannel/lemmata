# Harness upgrades after A100800

Read-only review of the A100800 run, from the logs in `lemmata-run` (`a100800-r1`, `a100800v2-r1..r3`, `-runner.log`, `-run.jsonl`), `a100800-recheck`, `~/oma` and the `oma_*.sh` scripts, plus the repo at `0e633e3202`.
I could not open the submission subagent's transcript (it isn't readable from here). The Left to Solve (LTS) friction below comes from its scripts, the `~/oma` logs and git history.

## 1. What worked and what slowed us down

**Timeline**
- First attempt (v1, one round, 9:08–9:52 PM): 44 min, 95 tool calls. Result: UNRESOLVED, with every n ≤ 10^25 checked.
- Second attempt (v2, with goal tree + round runner): r1 10m45 (11 calls), r2 17m49 (26 calls), r3 50m30 (89 calls), PROVED at 12:44 AM. That is 79 min and 126 calls.
- The comparator accepted the proof in 270 s: cold build of Challenge 151 s, of Solution 32 s. The recheck took 38 s.
- PROVED at 12:44 AM → commit in the LTS repo at 1:10 AM (ET): 26 min.

**What worked**
- The goal tree gave structure. Round 1 closed goals 6 and 8 in 11 calls. The tree went from 3 open leaves to 0 and nothing was flagged as a restatement.
- Lean checks are cheap and the kernel is the judge. All `check`, `register_lemma` and `goal_close` calls in round 3 took 43 s in total (slowest 13.6 s).
- Lemmas persisted on the whiteboard across attempts. The v2 run reused lemma ids 269–275 from v1.
- Verification held up. The axioms are only propext, Classical.choice and Quot.sound, and the terms match OEIS.
- The round runner and the Learn page worked unattended.

**What slowed us down**
1. **The time went to the model thinking, not to tools.** About 49 of round 3's 50 min was model time. Round 3 produced 196k output tokens (109k of them reasoning) at roughly 65 tokens/s. We have no per-call timestamps, so this is inferred.
2. **A detour in round 3.** Calls 4–53 (about 60%) built a computed "merger" table for weight 573. It only gave a bounded result (n ≤ 10^30, with exceptions). The real proof came from calls 66–89: nested blocks plus pigeonhole, valid for every n. Nobody recorded the detour as a dead end. The v2 run made 0 `dead_end_add` calls; Giuga made 40.
3. **Big certificate data passed through the model's output.** `certificate_table` printed 12 KB of hex into the model's context. The model then re-typed it into 7 chunk lemmas of about 850 chars each, plus 7 `lemma_add` rows. 2 of the 7 failed at first with "decide proved the proposition is false". That is consistent with copy errors, and they were fixed by re-dumping the hex through Sage.
4. **The 26 KB proof was sent twice.** `goal_certificate` returned the proof (26,192 chars) into context. The model then pasted it back as the `submit_verdict` argument (26,222 chars, 26% of round 3's tool-argument bytes, about 9k tokens, roughly 2 min of generation).
5. **Guessing Mathlib names.** Round 3 had 3 "Unknown identifier/constant" errors, e.g. `Nat.ModEq.add_mul_right`, `Nat.pow_sub_one_mul_self`. Four `check` calls were pure `#check`/`#print` lookups. 24 deprecation warnings (`dif_pos`, `if_neg`…) came back as noise, and one of them survives in the submitted proof. In v1 the only `lean_lsp` call was `lean_local_search`. `search_decls` returned the nearest match by name, not by meaning.
6. **Double bookkeeping.** Round 3 spent 19 `lemma_add` and 22 `register_lemma` calls on the same lemmas. That is 41 of the 89 calls (Giuga: 193 and 284).
7. **Context grows each round.** Input tokens per round were 7.0M, 11.1M and 24.3M (97% cached). Each round re-reads `goal_tree`, `whiteboard.read` (9–15 KB) and `get_challenge` (13 KB).
8. **Our automation tools went unused.** `portfolio`, `repair`, `step`, `batch_check` and the `lean_lsp` tools had 0 calls in the 126 v2 calls. They also had none in Giuga's 1,379 calls. Either they weren't needed or the prompt doesn't push them, and today we can't tell which.

**LTS pain**
- The proof was hand-ported with `oma_port.sh`. It takes the 7-line header from the skeleton, strips `goal_5_closed`, and appends `theorem OMA.solution : type_of% @OeisA100800.conjecture := by …`.
- **Toolchain drift.** We prove under Lean v4.35.0 and Mathlib v4.35.0 (`pins.env`). LTS's formal-conjectures (rev 9097e2f9) pins Lean v4.33.1, and `pins.env` lists a different formal-conjectures rev (ea8e3e19). So `convert hsum using 1; dsimp [z]; ring` failed in their checker ("`dsimp` made no progress"). The first patch (`try dsimp only`) failed, and the second (`have e … ring; rw [e]`) worked. Our own check passed, so nothing warned us.
- Submission needed a Windows-`gh` wrapper in WSL, a credential-helper fix (`oma_dbg.sh`), a background `beat` loop for the lease (about every 7 min), and a re-run after `set -e` aborted `oma_submit.sh` partway.
- About 12 one-off scripts in total. None is idempotent.

## 2. Proposed upgrades (ranked by impact ÷ effort)

| # | Upgrade | Fixes (evidence) | Impact | Size | Needs |
|---|---|---|---|---|---|
| 1 | **Submit a verdict by reference.** `submit_verdict(use_goal_certificate=true)` reads the proof server-side. `goal_certificate` returns a hash and a short summary instead of 26 KB. | #4: about 9k tokens, about 2 min, and a copy-error risk on every PROVED. | Every PROVED run is faster and safer. | S | verdict and lean servers |
| 2 | **Run telemetry.** Time-stamp each tool call. Write per-round stats (calls per tool, Lean seconds, error classes, tokens) into `run.jsonl` and the Learn page. | #1, #8: right now we infer where the time goes. This also tells us whether `portfolio`, `repair` and the rest are worth keeping. | Unblocks every later decision. | S | rounds runner, a Python log parser |
| 3 | **LTS pipeline: `lts port`, `lts check`, `lts submit`.** Port to the OMA template and lint it (OMA's `lint.py`). Run OMA's own check against its formal-conjectures rev and toolchain. Then run a resumable check → commit → push → PR sequence with the heartbeat built in. The PR step is gated on Jaden's go-ahead. | The LTS pain list: the 26 min from PROVED to commit, 2 patches, about 12 scripts, the `set -e` rerun. Drift gets caught right after PROVED, not at submit time. | About 15–20 min saved and fewer failed submits on every LTS problem. | M | `~/oma` clone, Windows `gh` |
| 4 | **Register certificate chunks by artifact.** `register_certificate(artifact)` registers the header, every chunk, the covering lemma and the whiteboard rows server-side. The hex never goes through the model. | #3: 2 of 7 chunks mis-copied, about 25 of round 3's calls (#18–#43), 12 KB of context. | Large finite checks become cheap and reliable. | S–M | `certificate_table` artifacts exist today |
| 5 | **Name help in `check`.** For an unknown identifier, return the 3 nearest real names with signatures. For a deprecated name, return the replacement. Add `lookup([names])` to batch `#check`, and improve `search_decls` with docstring text. Everything stays local. | #5: 3 unknown-name errors, 4 pure lookup calls, 24 noisy warnings, one deprecated call left in the final proof. | Fewer wasted calls and cleaner proofs. | S–M | local Loogle/rg index already present |
| 6 | **Round control.** Set a soft cap of about 25 min per round (`rounds.cmd` supports a cap today; set it lower). At each round start, show a "tried so far" list. A stall rule: no goal-tree change after N calls → the next prompt asks for the parameter-uniform lemma. Auto-record dead ends from the round log. | #2: roughly 30 min of round 3 on a bounded certificate, 0 dead ends recorded. | Fewer dead-end rounds, and new rounds don't repeat old work. | S | #2 for the stats; the existing runner |
| 7 | **One call to add a lemma.** `register_lemma(informal, name, …)` also creates or updates the whiteboard row. | #6: 19 `lemma_add` calls next to 22 `register_lemma` calls in round 3. | About 20% fewer calls. | S | whiteboard server |
| 8 | **Context diet.** `goals prompt` embeds a compact state (tree, key lemmas, dead ends). Add a `-Fresh` + brief mode, and trim `whiteboard.read` and `get_challenge` on re-reads. Measure first, because forking keeps the reasoning. | #7: 7M → 24M input tokens per round. | Lower plan usage and less risk of hitting the context limit. | S | #2 |
| 9 | **Sequence differential check.** One tool that runs the frozen Lean definition (`#eval`), the Sage version and the OEIS b-file side by side for the first N terms. | The recheck did this by hand with `terms.py`, `terms2.py` and `oeis_A100800.txt`. The agent used Sage 26× in v1 and 9× in v2 for orbits, unlinked to the Lean definition. | Fewer mismatched definitions; safe fast simulation. | S–M | `enumerate`, `sage`, `library.oeis` |
| 10 | **Campaign runner.** Take the `triage` ranking and run a queue of problems with time and token budgets and per-round stats. Auto-run `lts port` + `lts check`. Never auto-submit. | A100800 was one manual run. `triage` already ranks (warmup 40, known 25, open 5). | The main lever for proving more problems. | L | #2, #3, #6 |
| 11 | **Cross-problem lemma library.** Save kernel-checked lemmas (e.g. the digit-sum block, complement and carry identities) as a Lean module that new challenges can import. | Whiteboards are per challenge, and the Giuga board has 250+ lemmas of its own. Neighbouring OEIS problems repeat the same facts. | Fewer re-derivations. | M–L | challenge-prefix de-dup (see `harness-roadmap-plan.md`, blocker 1) |
| 12 | **LTS-pinned Lean project** (Lean v4.33.1 + their formal-conjectures rev) for LTS problems. Check there, or develop there. | Only if #3 shows drift is common. About 1.6 GB and about 35 s load for a second project. | Removes drift entirely. | L | decide after #3 |

**Prior art.** Most of it is already in the repo: lean-lsp-mcp 0.33.0 (goals, `lean_multi_attempt`, local search, Loogle), LeanHammer/Duper, Kimina, CaDiCaL, Sage, PARI and GAP. The prover profile has no network, so lean-lsp-mcp's semantic search (`lean_leansearch`, `lean_leanfinder`, `lean_state_search`, `lean_hammer_premise`) stays off. That is why #5 is a local index rather than another hosted service. Lean's official `lean-beam` is still beta, so I'd skip it for now.

## 3. Suggested plans (one branch and PR each, in build order)

1. **Plan F: telemetry and round control** (upgrades 2, 6, 8). PowerShell, a small Python log parser and prompts. Nothing trust-critical, small. Build first: it gives us the numbers for the rest and can be built in parallel with Plan G.
2. **Plan G: agent friction fixes** (1, 4, 5, 7, and 9 if there's room). Changes the lean, whiteboard, verdict and compute servers, so it needs careful review (the same risk profile as the goal-tree PR). Medium. It has the biggest per-run saving for the agent.
3. **Plan H: LTS pipeline** (3). New `lts` subcommands plus a PowerShell wrapper. Medium. It adds the "target toolchain" check and the resumable submit with the approval gate. It decides whether #12 is needed.
4. **Plan I: campaigns and reuse** (10, 11, and 12 if needed). Large. Start only after F–H give us per-round stats.

If you only do one thing this week: Plan G #1 and #4 plus Plan H. The first two remove most of the agent's wasted tokens, and Plan H removes most of the manual submission work.
