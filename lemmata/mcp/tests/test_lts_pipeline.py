"""H.3: LTS port, check and operator submission.

Everything runs against disposable git repositories (an OMA base, its fork and upstream as
local bare repos) with stub `gh`, `tools/oma.sh` (beat/release) and `tools/check.sh`; the real
OMA `tools/lint.py` is copied in. No live lease, push or pull request is ever made. The
A100800 acceptance case (real lint + checker on an isolated formal-conjectures copy) runs only
with LEMMATA_LTS_REAL=1.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import time
import unittest
from pathlib import Path

import _support as S

from lemmata_mcp import verdict_server

REAL_OMA = Path.home() / "oma"
ROOT = S.HOME / "scratch" / "lts"
TARGET_DEF = (
    "-- Left to Solve: {pid}\nnamespace Fake\n\nopen Nat\n\n"
    "set_option autoImplicit false in\nnoncomputable def lemmataLtsTarget : Prop := (\n  {prop}\n)\n\nend Fake"
)
POS_PROOF = """namespace Fake
theorem helper (n : ℕ) : n + 0 = n := rfl
end Fake

theorem goal_1_closed : Claim := (
by
  intro n
  exact Fake.helper n
)

theorem claim : Claim := goal_1_closed
"""
NEG_PROOF = "theorem claim_neg : ¬ Claim := by\n  unfold Claim Fake.lemmataLtsTarget\n  simp\n"

CHECK_STUB = r"""#!/usr/bin/env bash
# Stub of OMA's checker: same arguments, same verdict JSON and exit codes.
FILE="$1"; OUT="$(cd "$(dirname "$2")" && pwd)/$(basename "$2")"
WANT="$(python3 -I -c 'import json;print(json.load(open("data/catalog.json"))["meta"]["upstreamCommit"])')"
HAVE="$(git -C "$OMA_FC" rev-parse HEAD 2>/dev/null || echo none)"
echo "check $FILE fc=$HAVE token=${GH_TOKEN:-none}" >> "$STUB_LOG"
emit() { python3 -I -c 'import json,sys; print(json.dumps({"file": sys.argv[1], "verdict": sys.argv[2], "reason": sys.argv[3]}))' "$FILE" "$1" "$2" > "$OUT"; }
[ "$HAVE" = "$WANT" ] || { emit fault "formal-conjectures checkout is at $HAVE, expected $WANT"; exit 2; }
if grep -q BROKEN "$FILE"; then emit rejected "does not compile"; exit 1; fi
emit accepted "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
"""
OMA_STUB = r"""#!/usr/bin/env bash
UPSTREAM_REPO="example/open-math-agents"
echo "oma $*" >> "$STUB_LOG"
case "$1" in
  beat) [ -f "$STUB_STOP" ] && { echo "STOP: settled"; exit 3; }; echo ok ;;
  release) rm -f ".oma/leases/$2"; echo released ;;
  *) echo "stub: $1 refused" >&2; exit 9 ;;
esac
"""
GH_STUB = r"""#!/usr/bin/env python3
import json, os, subprocess, sys
state = os.environ["GH_STATE"]
prs = json.load(open(state)) if os.path.exists(state) else []
open(os.environ["STUB_LOG"], "a").write("gh " + " ".join(sys.argv[1:2] + sys.argv[2:3]) + "\n")
args = sys.argv[1:]
def opt(name):
    return args[args.index(name) + 1] if name in args else None
if args[:2] == ["auth", "status"]:
    sys.exit(0)
if args[:2] == ["pr", "list"]:
    print(json.dumps([p for p in prs if p["branch"] == opt("--head")])); sys.exit(0)
if args[:2] == ["pr", "create"]:
    branch = opt("--head").split(":")[-1]
    head = subprocess.run(["git", "ls-remote", os.environ["FORK"], "refs/heads/" + branch], capture_output=True, text=True).stdout.split()[0]
    url = "https://github.com/%s/pull/%d" % (opt("--repo"), len(prs) + 1)
    prs.append({"url": url, "headRefOid": head, "branch": branch, "body": open(opt("--body-file")).read()})
    json.dump(prs, open(state, "w")); print(url); sys.exit(0)
sys.exit(4)
"""


def sh(cwd: Path, *cmd: str) -> str:
    return subprocess.run(cmd, cwd=cwd, check=True, capture_output=True, text=True).stdout.strip()


def make_repo(path: Path, files: dict[str, str]) -> str:
    path.mkdir(parents=True)
    sh(path, "git", "init", "-q", "-b", "main")
    for rel, text in files.items():
        (path / rel).parent.mkdir(parents=True, exist_ok=True)
        (path / rel).write_text(text)
    sh(path, "git", "add", "-A")
    sh(path, "git", "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "base")
    return sh(path, "git", "rev-parse", "HEAD")


def challenge(pid: str, prop: str) -> str:
    cid = S.freeze_fixture(pid, "Fake.lemmataLtsTarget", TARGET_DEF.format(pid=pid, prop=prop))
    verdict_server.connect().execute(
        "INSERT OR IGNORE INTO left_to_solve_briefs VALUES (?, ?, ?, ?)", (cid, pid, "u", "brief")
    )
    return cid


def accept(cid: str, verdict: str, proof: str | None = None, witness: dict | None = None) -> int:
    cert = json.dumps({"proof": proof, "witness": witness, "summary": None, "evidence": None})
    cur = verdict_server.connect().execute(
        "INSERT INTO submissions (challenge_id, verdict, accepted, reason, certificate, log,"
        " created_at) VALUES (?, ?, 1, 'fixture', ?, NULL, ?)",
        (cid, verdict, cert, time.time()),
    )
    return int(cur.lastrowid)


class LtsPipeline(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        ROOT.mkdir(parents=True)
        cls.fc_rev = make_repo(ROOT / "fc", {
            "lean-toolchain": "leanprover/lean4:v4.33.1\n",
            "lake-manifest.json": json.dumps({"packages": [{"name": "mathlib", "rev": "9097e2f9"}]}),
        })  # fmt: skip
        make_repo(ROOT / "fc-other", {"lean-toolchain": "leanprover/lean4:v4.35.0\n"})
        problems = [
            {"id": pid, "decl": pid, "module": "FakeMod", "kind": "open"}
            for pid in ("Fake.target", "Fake.neg", "Fake.replay", "Fake.conflict", "Fake.campaign")
        ]
        catalog = {"meta": {"upstreamCommit": cls.fc_rev}, "problems": problems}
        oma = ROOT / "oma"
        lint_py = (REAL_OMA / "tools" / "lint.py").read_text(encoding="utf-8")
        cls.base = make_repo(oma, {
            "data/catalog.json": json.dumps(catalog), "tools/lint.py": lint_py,
            "tools/check.sh": CHECK_STUB, "tools/oma.sh": OMA_STUB, ".gitignore": ".oma/\n",
            "proofs/Other.lean": "-- someone else's proof\n",
        })  # fmt: skip
        for bare in ("upstream.git", "fork.git"):
            sh(ROOT, "git", "init", "-q", "--bare", bare)
            sh(oma, "git", "push", "-q", str(ROOT / bare), "main")
        sh(oma, "git", "remote", "add", "origin", str(ROOT / "fork.git"))
        (oma / ".oma" / "leases").mkdir(parents=True)
        for pid in ("Fake.target", "Fake.neg"):
            (oma / ".oma" / "leases" / pid).write_text("LEASE-" + pid)
        stub_bin = ROOT / "bin"
        stub_bin.mkdir()
        (stub_bin / "gh").write_text(GH_STUB)
        (stub_bin / "gh").chmod(0o755)
        cls.oma, cls.log, cls.gh_state = oma, ROOT / "stub.log", ROOT / "gh.json"
        cls.env = {
            "PATH": f"{stub_bin}:{os.environ['PATH']}", "STUB_LOG": str(cls.log),
            "GH_STATE": str(cls.gh_state), "FORK": str(ROOT / "fork.git"),
            "STUB_STOP": str(ROOT / "stop"), "OMA_FC": str(ROOT / "fc"),
            "LEMMATA_LTS_FORK_OWNER": "tester", "GH_TOKEN": "must-not-reach-checker",
        }  # fmt: skip
        skeleton = (
            "import FakeMod\n\n-- Problem: {pid}\n-- Credit: @tester\n-- Prove EXACTLY this target.\n\n"
            "theorem OMA.solution : type_of% @{pid} := by\n  sorry\n"
        )
        cls.skeletons = {}
        for pid in ("Fake.target", "Fake.neg", "Fake.replay", "Fake.conflict"):
            path = ROOT / f"{pid}.skeleton.lean"
            path.write_text(skeleton.format(pid=pid))
            cls.skeletons[pid] = str(path)
        cls.pos = challenge("Fake.target", "∀ (n : ℕ), n + 0 = n")
        accept(cls.pos, "PROVED", POS_PROOF)
        cls.neg = challenge("Fake.neg", "∀ (n : ℕ), n = 0")
        accept(cls.neg, "DISPROVED", NEG_PROOF)
        accept(challenge("Fake.replay", "∀ (n : ℕ), n < 5"), "DISPROVED", witness={"n": 7})
        conflict = challenge("Fake.conflict", "True")
        accept(conflict, "PROVED", "theorem claim : Claim := trivial\n")
        accept(conflict, "DISPROVED", "theorem claim_neg : ¬ Claim := sorry\n")

    def lts(self, *args: str, env: dict | None = None, ok: bool | None = None) -> dict:
        proc = S.cli("lts", *args, "--oma", str(self.oma), check=False, env={**self.env, **(env or {})})  # fmt: skip
        out = json.loads(proc.stdout.strip().splitlines()[-1])
        if ok is not None:
            self.assertEqual(proc.returncode == 0, ok, out)
        return out

    def calls(self, word: str) -> int:
        text = self.log.read_text() if self.log.exists() else ""
        return sum(word in line for line in text.splitlines())

    def remote_head(self, branch: str) -> str | None:
        out = sh(ROOT, "git", "ls-remote", str(ROOT / "fork.git"), f"refs/heads/{branch}").split()
        return out[0] if out else None

    def test_1_port_positive_and_negated(self) -> None:
        r = self.lts("port", "Fake.target", "--skeleton", self.skeletons["Fake.target"], ok=True)
        self.assertEqual(r["status"], "ported", r)
        self.assertTrue(r["lint"]["ok"], r["lint"])
        text = (S.HOME / "state" / "lts" / "Fake.target" / "oma" / "proofs" / "Fake.target.lean").read_text()  # fmt: skip
        self.assertTrue(text.startswith("import FakeMod\n"))
        self.assertIn("-- Credit: @tester", text)  # skeleton header kept
        self.assertIn("theorem OMA.solution : type_of% @Fake.target := by\n  intro n", text)
        self.assertNotIn("goal_1_closed", text)
        self.assertNotIn("Claim", text)
        self.assertFalse((self.oma / "proofs" / "Fake.target.lean").exists())  # operator tree safe
        self.assertEqual(sh(self.oma, "git", "status", "--porcelain"), "")
        n = self.lts("port", "Fake.neg", "--skeleton", self.skeletons["Fake.neg"], ok=True)
        neg = (S.HOME / "state" / "lts" / "Fake.neg" / "oma" / "proofs" / "Fake.neg.lean").read_text()  # fmt: skip
        self.assertIn("theorem OMA.disproof : ¬ (type_of% @Fake.neg) := by", neg)
        self.assertIn("def Claim : Prop := Fake.lemmataLtsTarget", neg)  # local helper proposition
        self.assertNotIn("set_option", neg)
        again = self.lts(
            "port", "Fake.target", "--skeleton", self.skeletons["Fake.target"], ok=True
        )
        self.assertEqual(again["port_sha256"], r["port_sha256"])  # deterministic rerun
        self.assertEqual(n["status"], "ported")

    def test_2_refusals(self) -> None:
        r = self.lts("port", "Fake.replay", "--skeleton", self.skeletons["Fake.replay"], ok=False)
        self.assertIn("replay-only", r["reason"])
        r = self.lts("port", "Fake.conflict", "--skeleton", self.skeletons["Fake.conflict"], ok=False)  # fmt: skip
        self.assertIn("conflicting", r["reason"])
        r = self.lts("port", "Fake.target", "--skeleton", self.skeletons["Fake.neg"], ok=False)
        self.assertIn("no placeholder", r["reason"])  # a skeleton for another declaration
        r = self.lts("check", "Fake.nothing", ok=False)
        self.assertIn("nothing ported", r["reason"])

    def test_3_check_wrong_fc_and_expiry(self) -> None:
        self.lts("port", "Fake.target", "--skeleton", self.skeletons["Fake.target"], ok=True)
        wrong = self.lts("check", "Fake.target", "--fc", str(ROOT / "fc-other"), ok=False)
        self.assertEqual((wrong["status"], wrong["drift_class"]), ("fault", "wrong_fc"))
        ok = self.lts("check", "Fake.target", ok=True)
        self.assertEqual(ok["status"], "accepted", ok)
        self.assertEqual((ok["toolchain"], ok["mathlib_rev"]), ("leanprover/lean4:v4.33.1", "9097e2f9"))  # fmt: skip
        self.assertTrue(ok["harness_verdict_unchanged"])
        self.assertGreaterEqual(self.calls("oma beat Fake.target"), 1)  # held lease kept alive
        self.assertEqual(self.calls("oma next"), 0)  # never acquires a lease
        self.assertEqual(self.calls("token=must-not-reach-checker"), 0)  # no credentials
        journal = json.loads((S.HOME / "state" / "lts" / "Fake.target" / "state.json").read_text())
        self.assertEqual(journal["first_check"]["drift_class"], "wrong_fc")
        # Expired: the file changes after the check.
        work_file = S.HOME / "state" / "lts" / "Fake.target" / "oma" / "proofs" / "Fake.target.lean"
        original = work_file.read_bytes()
        work_file.write_bytes(original + b"\n-- edited\n")
        r = self.lts("submit", "Fake.target", ok=False)
        self.assertIn("no fresh accepted check", r["reason"])
        self.lts("port", "Fake.target", "--skeleton", self.skeletons["Fake.target"], ok=True)
        edited = list(
            (S.HOME / "state" / "lts" / "Fake.target" / "candidates").glob("edited-*.lean")
        )
        self.assertTrue(edited)  # the operator's edit was kept
        self.assertEqual(work_file.read_bytes(), original)

    def test_4_gate_injected_failures_and_one_pr(self) -> None:
        pid, branch = "Fake.target", "oma/Fake.target"
        self.lts("port", pid, "--skeleton", self.skeletons[pid], ok=True)
        port_sha = self.lts("check", pid, ok=True)["port_sha256"]
        ready = self.lts("submit", pid, ok=True)
        self.assertEqual(ready["stage"], "ready_for_approval")
        self.assertTrue(ready["requires_approval"])
        self.assertTrue(ready["lease"]["lease_held"])
        self.assertIsNone(self.remote_head(branch))  # zero pushes
        self.assertEqual(self.calls("gh pr"), 0)  # zero PR calls
        r = self.lts("submit", pid, "--approve-pr", "0" * 64, ok=False)
        self.assertIn("does not match", r["reason"])
        self.assertIsNone(self.remote_head(branch))
        for stage in ("commit", "push"):
            r = self.lts("submit", pid, "--approve-pr", port_sha, env={"LEMMATA_LTS_FAIL_AFTER": stage}, ok=False)  # fmt: skip
            self.assertIn(f"injected failure after {stage}", r["reason"])
        self.assertEqual(self.remote_head(branch), ready["commit"])  # pushed once, then crashed
        self.assertEqual(self.calls("gh pr"), 0)
        done = self.lts("submit", pid, "--approve-pr", port_sha, ok=True)
        self.assertEqual(done["stage"], "submitted", done)
        prs = json.loads(self.gh_state.read_text())
        self.assertEqual([p["headRefOid"] for p in prs], [ready["commit"]])  # exactly one PR
        self.assertIn("Lease: LEASE-Fake.target", prs[0]["body"])
        self.assertEqual(self.calls("oma release Fake.target"), 1)
        again = self.lts("submit", pid, "--approve-pr", port_sha, ok=True)
        self.assertEqual(again["pr_url"], done["pr_url"])
        self.assertEqual(len(json.loads(self.gh_state.read_text())), 1)
        changed = sh(ROOT, "git", "--git-dir", str(ROOT / "fork.git"), "diff", "--name-only", self.base, ready["commit"])  # fmt: skip
        self.assertEqual(changed, "proofs/Fake.target.lean")  # exactly one file

    def test_5_resume_after_pr_and_duplicate_remote_pr(self) -> None:
        pid, branch = "Fake.neg", "oma/Fake.neg"
        self.lts("port", pid, "--skeleton", self.skeletons[pid], ok=True)
        port_sha = self.lts("check", pid, ok=True)["port_sha256"]
        ready = self.lts("submit", pid, ok=True)
        # Someone (a crashed earlier run) already pushed and opened the PR for this head.
        private = S.HOME / "state" / "lts" / pid / "oma"
        sh(
            private,
            "git",
            "push",
            "-q",
            str(ROOT / "fork.git"),
            f"{ready['commit']}:refs/heads/{branch}",
        )
        prs = json.loads(self.gh_state.read_text()) if self.gh_state.exists() else []
        prs.append({"url": "https://github.com/x/pull/77", "headRefOid": ready["commit"], "branch": branch, "body": ""})  # fmt: skip
        self.gh_state.write_text(json.dumps(prs))
        creates = self.calls("gh pr")
        r = self.lts("submit", pid, "--approve-pr", port_sha, env={"LEMMATA_LTS_FAIL_AFTER": "pr"}, ok=False)  # fmt: skip
        self.assertIn("after pr", r["reason"])
        journal = json.loads((S.HOME / "state" / "lts" / pid / "state.json").read_text())
        self.assertEqual((journal["stage"], journal["pr_url"]), ("pr_open", "https://github.com/x/pull/77"))  # fmt: skip
        done = self.lts("submit", pid, "--approve-pr", port_sha, ok=True)
        self.assertEqual(done["pr_url"], "https://github.com/x/pull/77")
        self.assertEqual(len([p for p in json.loads(self.gh_state.read_text()) if p["branch"] == branch]), 1)  # fmt: skip
        self.assertEqual(self.calls("gh pr") - creates, 2)  # two lists, no create
        # A settled lease (STOP) suppresses publication entirely.
        (ROOT / "stop").write_text("1")
        try:
            r = self.lts("submit", "Fake.target", "--approve-pr", "1" * 64, ok=False)
            self.assertFalse(r.get("pr_url"))
        finally:
            (ROOT / "stop").unlink()

    @unittest.skipUnless(os.environ.get("LEMMATA_LTS_REAL") == "1", "set LEMMATA_LTS_REAL=1")
    def test_9_a100800_real_lint_and_checker(self) -> None:
        """Isolated: the real A100800 state copied, ~/oma only read (cloned --shared), and a
        copy of its formal-conjectures checkout (check.sh writes into the checkout it uses)."""
        S.copy_real_state()
        pid = "OeisA100800.conjecture"
        brief = (REAL_OMA / ".oma" / "briefs" / f"{pid}.txt").read_text(encoding="utf-8")
        from lemmata_mcp.lts_pipeline import _skeleton_from_brief

        skeleton = ROOT / "a100800-skeleton.lean"
        skeleton.write_text(_skeleton_from_brief(brief))
        fc = Path(os.environ.get("LEMMATA_LTS_FC_COPY") or ROOT / "fc-a100800")
        if not fc.exists():
            sh(ROOT, "cp", "-a", str(REAL_OMA / ".oma" / "formal-conjectures"), str(fc))
        env = {"OMA_FC": str(fc), "PATH": os.environ["PATH"]}
        run = lambda *a: json.loads(S.cli("lts", *a, "--oma", str(REAL_OMA), check=False, env=env, timeout=7200).stdout.strip().splitlines()[-1])  # noqa: E731  # fmt: skip
        ported = run("port", pid, "--skeleton", str(skeleton))
        self.assertEqual(ported["status"], "ported", ported)
        first = run("check", pid)
        print("\n  first check:", first["status"], first["reason"], first["toolchain"])
        self.assertEqual(first["status"], "rejected", first)
        log = Path(first["log_path"]).read_text()
        self.assertIn("dsimp", log)
        confirmed = run("check", pid, "--confirm-drift", "dsimp made no progress under v4.33.1; passes under harness v4.35.0")  # fmt: skip
        self.assertEqual(confirmed["status"], "rejected")
        corrected = ROOT / "a100800-corrected.lean"
        corrected.write_text(sh(REAL_OMA, "git", "show", "0beeffa6:proofs/OeisA100800.conjecture.lean") + "\n")  # fmt: skip
        adapted = run("port", pid, "--skeleton", str(skeleton), "--adapter", str(corrected))
        self.assertEqual(adapted["status"], "ported", adapted)
        final = run("check", pid)
        self.assertEqual(final["status"], "accepted", final)
        self.assertEqual(final["toolchain"], "leanprover/lean4:v4.33.1")
        again = run("port", pid, "--skeleton", str(skeleton), "--adapter", str(corrected))
        self.assertEqual(again["port_sha256"], adapted["port_sha256"])
        journal = json.loads((S.HOME / "state" / "lts" / pid / "state.json").read_text())
        self.assertTrue(journal["first_check"]["drift_class"].startswith("confirmed"))
        self.assertEqual(journal["check"]["status"], "accepted")  # rerun kept the check
        print("  journal:", json.dumps({k: journal[k] for k in ("stage", "port_sha256", "base")}))
        shutil.rmtree(fc, ignore_errors=True) if not os.environ.get("LEMMATA_LTS_FC_COPY") else None


if __name__ == "__main__":
    unittest.main()
