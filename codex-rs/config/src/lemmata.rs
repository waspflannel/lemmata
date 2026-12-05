//! Fork-only `[lemmata]` settings for the math-only lemmata shell.
//! Kept in its own module so upstream rebases only touch one field and one re-export.

use codex_protocol::ToolName;
use schemars::JsonSchema;
use serde::Deserialize;
use serde::Serialize;

/// Separates a tool namespace from its name in `allowed_tools` entries.
const NAMESPACE_SEPARATOR: char = '/';

/// `[lemmata]` table in `config.toml`.
#[derive(Serialize, Deserialize, Debug, Clone, Default, PartialEq, Eq, JsonSchema)]
// A typo here must fail loudly: an ignored `mode` key would silently disable every lemmata guard.
#[serde(deny_unknown_fields)]
#[schemars(deny_unknown_fields)]
pub struct LemmataToml {
    /// The single fork switch. When true, app-server skips non-math extensions
    /// and every thread gets a hard tool allowlist.
    #[serde(default)]
    pub mode: bool,
    /// Research role: lets the web search extension install. Only honored in lemmata mode.
    #[serde(default)]
    pub research: bool,
    /// Hard tool allowlist used in lemmata mode. Entries are `name` or `namespace/name`
    /// (for example `mcp__lemmata/lean_check` or `web/run`). Missing means no tools.
    pub allowed_tools: Option<Vec<String>>,
    /// Proof checks before a lemma counts as proved or a verdict is accepted. Read by the
    /// lemmata math servers (`lemmata_mcp.audit`); Codex only validates the keys.
    pub checks: Option<LemmataChecksToml>,
    /// Bounded tactic/SMT/brute-force pass on open goals before each round. Read by
    /// `lemmata-mcp goals cheap`; Codex only validates the keys.
    pub cheap_pass: Option<LemmataCheapPassToml>,
}

/// `[lemmata.checks]`. Unset keys take the math servers' defaults (the strict ones).
#[derive(Serialize, Deserialize, Debug, Clone, Default, PartialEq, Eq, JsonSchema)]
#[serde(deny_unknown_fields)]
#[schemars(deny_unknown_fields)]
pub struct LemmataChecksToml {
    /// Replay every proved lemma with leanchecker in a fresh sandboxed project (default true).
    pub replay_lemmas: Option<bool>,
    /// `reject` (default) or `allow`: whether native_decide (`Lean.ofReduceBool`) may certify.
    pub native_decide: Option<String>,
    /// A witness DISPROVED also needs a comparator-checked `claim_neg` (default true).
    pub witness_needs_lean: Option<bool>,
    /// Time limit of each replay step, in seconds (default 1800).
    pub replay_timeout_s: Option<u64>,
}

/// `[lemmata.cheap_pass]`. Unset keys take the math servers' defaults.
#[derive(Serialize, Deserialize, Debug, Clone, Default, PartialEq, Eq, JsonSchema)]
#[serde(deny_unknown_fields)]
#[schemars(deny_unknown_fields)]
pub struct LemmataCheapPassToml {
    /// Run the pass before each round (default true; `rounds.ps1 -NoCheapPass` skips it).
    pub enabled: Option<bool>,
    /// Total time for one pass, in seconds (default 600).
    pub budget_s: Option<u64>,
    /// Open goals tried per pass (default 6).
    pub max_goals: Option<u64>,
    /// Lean tactics tried one at a time on each goal.
    pub tactics: Option<Vec<String>>,
    /// Time limit per tactic, in seconds (default 20).
    pub tactic_timeout_s: Option<u64>,
    /// Try z3 when the Python `z3` module is installed (default true).
    pub smt: Option<bool>,
    /// z3 time limit per goal, in seconds (default 10).
    pub smt_timeout_s: Option<u64>,
    /// Small-value search over the translated statement (default true).
    pub brute_force: Option<bool>,
    /// Points evaluated per goal (default 200000).
    pub brute_force_points: Option<u64>,
    /// Brute-force time limit per goal, in seconds (default 60).
    pub brute_force_s: Option<u64>,
}

impl LemmataToml {
    /// Whether the research role may install web search.
    pub fn allows_web_search(&self) -> bool {
        !self.mode || self.research
    }

    /// The hard allowlist when lemmata mode is on; `None` leaves tool selection alone.
    pub fn tool_allowlist(&self) -> Option<Vec<ToolName>> {
        if !self.mode {
            return None;
        }
        let entries = self.allowed_tools.as_deref().unwrap_or_default();
        Some(entries.iter().map(|entry| parse_tool_name(entry)).collect())
    }
}

fn parse_tool_name(entry: &str) -> ToolName {
    match entry.split_once(NAMESPACE_SEPARATOR) {
        Some((namespace, name)) => ToolName::namespaced(namespace, name),
        None => ToolName::plain(entry),
    }
}
