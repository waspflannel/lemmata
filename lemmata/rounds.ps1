<#
.SYNOPSIS
Chain headless Astra rounds on one frozen challenge until a stop rule fires.

.DESCRIPTION
Each round is one `codex exec --profile lemmata` run that forks the previous round's thread
(or starts fresh with -Fresh). Per round N the runner writes, under -OutDir:
  <Name>-r<N>-prompt.txt        the round prompt (UTF-8, no BOM)
  <Name>-r<N>-launch.cmd        the exact cmd launch, rerunnable by hand
  <Name>-r<N>.log               codex JSONL output
  <Name>-r<N>-timings.jsonl     runner-observed clocks of each MCP tool call (ids only)
  <Name>-r<N>-last-message.txt  the final agent message
and appends one record per attempt to <Name>-run.jsonl (schema_version 2: tool-call stats,
error classes, Lean/busy/unobserved seconds and token usage from `lemmata-mcp telemetry`).
Runner messages go to <Name>-runner.log.

Round length: -RoundTargetMinutes (default 25) is a soft target stated in the prompt; a
healthy round is never killed for crossing it. -RoundCapHours (default 0.5) is the hard cap
that kills the round. After each round `goals record-attempt` records attributable failed
attempts as dead ends and, after -StallCalls calls without a goal-tree transition, a stall
that the next prompt turns into a request for a parameter-uniform lemma.

-Brief makes every prompt the compact handoff (`goals prompt --brief`, at most 8 KiB);
-Fresh starts each round in a new session. -Resume keeps the run's earlier -Fresh/-Brief
choice unless the switch is given again (the override is logged).

Stop rules: an accepted PROVED/DISPROVED (verdict), -NoProgressRounds consecutive rounds without
goal-tree progress (no-progress), -MaxRounds (max-rounds), -TimeCapHours (time-cap), or the same
round failing twice (failed). Progress and the verdict come from `lemmata-mcp goals snapshot`
(goal tree). Without the goals CLI, progress is unknown (never counts as no progress) and the
verdict is read from the round log's accepted submit_verdict result.

-Resume continues from the last successful round's thread; the time cap restarts on -Resume.

-Learn: after a verdict, no-progress or max-rounds stop, one more fork of the last thread writes
an explanation (<Name>-learn.md, prompt from `goals prompt --learn`), then `lemmata-mcp learn`
renders <Name>-learn.html, a self-contained page with the goal tree and Lean sources.

-StoryMode: every round prompt (first, brief, custom template or fallback) also asks the agent
to work in story mode: the coordinator assigns separate scenarios to parallel workers within
the same round cap, with two story attempts per scenario. After each round `goals stories --out` copies the stories into
<Name>-stories.json (the portable checkpoint; the whiteboard stays authoritative) and the log
names leaf, obstacle, checked/total steps and the first open step. Stories never count as
progress. -Resume keeps the run's earlier -StoryMode choice unless the switch is given again.

Runs only on the ChatGPT login in %USERPROFILE%\.lemmata; API keys are removed from the
environment, and the runner stops if the login is not ChatGPT.

.EXAMPLE
lemmata\rounds.cmd -Challenge 5f8c55c0733a5f9e -Name giuga -Fork 01a21f84-1721-7ad1-a3b4-33090053de2e -MaxRounds 3

.EXAMPLE
lemmata\rounds.cmd -Challenge <id> -Name even -MaxRounds 2 -DryRun   # write round 1 files, launch nothing

.EXAMPLE
lemmata\rounds.cmd -Challenge <id> -Name even -Learn -DryRun   # also write the Learn step's files

.EXAMPLE
lemmata\rounds.cmd -Challenge <id> -Name e699 -StoryMode -Learn
#>
param(
    [Parameter(Mandatory)][string]$Challenge,
    [Parameter(Mandatory)][string]$Name,
    [string]$Fork,
    [switch]$Fresh,
    [ValidateRange(1, 1000)][int]$MaxRounds = 10,
    [ValidateRange(0, 1000)][int]$NoProgressRounds = 2,
    [ValidateRange(0.01, 1000)][double]$TimeCapHours = 12,
    [ValidateRange(0.01, 1000)][double]$RoundCapHours = 0.5,
    [ValidateRange(1, 6000)][int]$RoundTargetMinutes = 25,
    [ValidateRange(1, 10000)][int]$StallCalls = 12,
    [switch]$Brief,
    [string]$AttemptId,
    [string]$Model = 'gpt-6.2-astra',
    [string]$Effort = 'max',
    [string]$OutDir = (Join-Path $env:USERPROFILE 'lemmata-run'),
    [string]$PromptTemplate,
    [string]$FirstPrompt,
    [string]$WebhookEnv = (Join-Path $env:USERPROFILE 'lemmata-run\t3_webhook.env'),
    [switch]$Resume,
    [switch]$Learn,
    [switch]$StoryMode,
    [switch]$DryRun
)

$ErrorActionPreference = 'Stop'
# wsl.exe passes the Linux program's UTF-8 bytes through; decode them as UTF-8.
[Console]::OutputEncoding = [Text.Encoding]::UTF8
$utf8 = New-Object Text.UTF8Encoding($false)

# These values land in a cmd line: allow only plain tokens.
foreach ($pair in @(@('Challenge', $Challenge), @('Name', $Name), @('Model', $Model), @('Effort', $Effort))) {
    if ($pair[1] -notmatch '^[A-Za-z0-9._-]+$') { throw "-$($pair[0]) must match [A-Za-z0-9._-]+" }
}
$idPattern = '^[0-9a-fA-F-]{36}$'
if ($Fork -and $Fork -notmatch $idPattern) { throw '-Fork must be a thread id (uuid)' }
if ($Fork -and $Fresh) { throw 'Use -Fork or -Fresh, not both' }
if ($AttemptId -and $AttemptId -notmatch $idPattern) { throw '-AttemptId must be a uuid' }
$reservedAttempt = $AttemptId
foreach ($file in @($PromptTemplate, $FirstPrompt)) {
    if ($file -and -not (Test-Path -LiteralPath $file)) { throw "No such file: $file" }
}
$OutDir = (New-Item -ItemType Directory -Force $OutDir).FullName
$runLog = Join-Path $OutDir "$Name-runner.log"
$runJsonl = Join-Path $OutDir "$Name-run.jsonl"

function Write-Log($text) {
    $line = "$((Get-Date).ToString('yyyy-MM-dd HH:mm:ss')) $text"
    Write-Host $line
    [IO.File]::AppendAllText($runLog, "$line`r`n", $utf8)
}

# --- Main checkout, WSL distro, codex (as start.ps1) -------------------------------
$here = Split-Path -Parent $PSScriptRoot
$root = $here
if (Get-Command git -ErrorAction SilentlyContinue) {
    $worktrees = git -C $here worktree list --porcelain
    if ($LASTEXITCODE -eq 0 -and $worktrees) {
        $root = ($worktrees[0] -replace '^worktree ', '') -replace '/', '\'
    }
}
$pins = Join-Path $root 'lemmata\mcp\lemmata_mcp\pins.env'
$distro = (Select-String -Path $pins -Pattern '^WSL_DISTRO=(.+)$').Matches[0].Groups[1].Value
$codex = Join-Path $root 'codex-rs\target\release\codex.exe'
if (-not (Test-Path $codex)) { throw "No release build at $codex (see start.ps1)" }
$codexHome = Join-Path $env:USERPROFILE '.lemmata'
$work = Join-Path $codexHome 'work'
$env:CODEX_HOME = $codexHome
# Never let an API key reach this Codex: lemmata runs on the ChatGPT login only.
Remove-Item Env:OPENAI_API_KEY, Env:CODEX_API_KEY -ErrorAction SilentlyContinue

# Read-only status check; it never logs in or out.
$ErrorActionPreference = 'Continue'
$loginText = (& $codex login status 2>&1 | ForEach-Object { "$_" }) -join "`n"
$ErrorActionPreference = 'Stop'
if ($loginText -notmatch 'Logged in using ChatGPT') {
    throw "$codexHome is not on the ChatGPT login. Run lemmata\start.cmd first."
}

# --- WSL side: lemmata-mcp goals (goal tree CLI) ------------------------------------
# Returns stdout lines, or $null when the command fails or does not exist yet.
function Invoke-Mcp([string[]]$McpArgs) {
    $ErrorActionPreference = 'Continue'
    $out = & wsl.exe -d $distro --cd '~' --exec .lemmata/bin/lemmata-mcp @McpArgs 2>$null
    if ($LASTEXITCODE -ne 0) { return $null }
    , @($out | ForEach-Object { "$_" })
}

function Invoke-Goals([string[]]$GoalArgs) { Invoke-Mcp (@('goals') + $GoalArgs) }

function Get-Snapshot([int]$N, [string]$Phase, [string]$Thread) {
    $goalArgs = @('snapshot', $Challenge, '--round', "$N", '--phase', $Phase)
    if ($Thread) { $goalArgs += @('--thread', $Thread) }
    $out = Invoke-Goals $goalArgs
    $line = if ($out) { $out | Where-Object { $_.Trim() } | Select-Object -Last 1 }
    if (-not $line) { return $null }
    try { $line | ConvertFrom-Json } catch { $null }
}

. (Join-Path $PSScriptRoot 'launch.ps1')

# Run files as WSL paths, for lemmata-mcp arguments.
$outWsl = (& wsl.exe -d $distro --exec wslpath -a $OutDir | Select-Object -First 1)

function Get-Json([string[]]$McpArgs) {
    $out = Invoke-Mcp $McpArgs
    $line = if ($out) { $out | Where-Object { $_.Trim() } | Select-Object -Last 1 }
    if (-not $line) { return $null }
    try { $line | ConvertFrom-Json } catch { $null }
}

function Write-GapReport($gap, $completed) {
    $leaves = @($gap.open_goals | ForEach-Object {
        $statement = if ($_.lean_statement -eq 'Claim') { $gap.claim } else { $_.lean_statement }
        "#$($_.id) $statement"
    }) -join ' | '
    $steps = @($gap.story_steps | ForEach-Object { "$($_.story)/$($_.step_id) $($_.statement)" }) -join ' | '
    Write-Log "proof gap after $completed calls: [$leaves], steps [$steps], latest lemma $($gap.latest_checked.id), dead end $($gap.latest_dead_end.id), counterexample $($gap.latest_counterexample.id). $($gap.advice)"
}

$templateWsl = $null
if ($PromptTemplate) {
    $templateWsl = (& wsl.exe -d $distro --exec wslpath -a ((Resolve-Path -LiteralPath $PromptTemplate).Path) | Select-Object -First 1)
}

# Used only when `goals prompt` is unavailable. {problem} and {round} are filled in.
$fallbackPrompt = @'
Round {round} on challenge {problem}. Work on challenge {problem}. Frozen statement unchanged; same certificate rules.
Read the whiteboard first and build on what earlier rounds recorded; do not re-derive or restate known lemmas.
This round must make Lean-checked progress: prove or refute a new lemma that narrows the open cases.
End with `submit_verdict` (UNRESOLVED citing lemma ids, or PROVED/DISPROVED with a certificate).
'@

# -StoryMode adds this request to whichever prompt was selected; lemmata-math.md has the rules.
$storyRequest = "`n`nStory mode: work on challenge $Challenge in story mode (see Story mode in your" +
    " instructions). Within the round cap, resume active stories and assign distinct scenarios" +
    " to parallel Story workers. Pass each worker its goal and stable scenario name for op=start.`n"

# Copies the stories into <Name>-stories.json and logs one line per story. $null when story mode
# is off or the export fails (a reporting gap only: the whiteboard keeps the stories).
function Export-Stories([string]$When) {
    if (-not $StoryMode) { return $null }
    $file = Join-Path $OutDir "$Name-stories.json"
    $result = Get-Json @('goals', 'stories', $Challenge, '--out', "$outWsl/$Name-stories.json")
    if (-not $result) { Write-Log "stories ($When): export unavailable"; return $null }
    $list = @($result.stories)
    if (-not $list.Count) { Write-Log "stories ($When): none yet" }
    foreach ($s in $list) {
        $open = if ($s.first_open) { "first open step $($s.first_open.step_id)" } else { 'no open step' }
        $obstacle = if ($s.obstacle) { $s.obstacle } else { '(not named yet)' }
        Write-Log "story $($s.story_no) ($When): $($s.status), leaf $($s.goal_id), stage $($s.stage), obstacle: $obstacle; checked $($s.checked)/$($s.total), $open; $file"
    }
    $result
}

function Get-RoundPrompt([int]$N) {
    $target = "`n`nTime: aim to finish this round within $RoundTargetMinutes minutes (soft target)." +
        " The hard cap is $([Math]::Round($RoundCapHours * 60)) minutes; record what you established" +
        " (lemmas, dead ends) before then.`n"
    if ($N -eq 1 -and $FirstPrompt) { return [IO.File]::ReadAllText((Resolve-Path -LiteralPath $FirstPrompt).Path) + $target }
    $goalArgs = @('prompt', $Challenge, '--round', "$N")
    if ($templateWsl) { $goalArgs += @('--template', $templateWsl) }
    if ($Brief) { $goalArgs += '--brief' }
    $out = Invoke-Goals $goalArgs
    if ($null -ne $out) { return ($out -join "`n") + $target }
    Write-Log "goals prompt unavailable; using the built-in round prompt"
    $text = if ($PromptTemplate) { [IO.File]::ReadAllText((Resolve-Path -LiteralPath $PromptTemplate).Path) } else { $fallbackPrompt }
    $text.Replace('{problem}', $Challenge).Replace('{round}', "$N") + $target
}

# --- Round log parsing ---------------------------------------------------------------
# A retry appends to the same log, so only the last launch attempt counts. Within it, the first
# thread.started is the next fork target; `error` items are noise and ignored.
function Read-RoundLog([string]$Log) {
    $result = @{ thread = $null; completed = $false; verdict = $null }
    if (-not (Test-Path $Log)) { return $result }
    foreach ($line in [IO.File]::ReadLines($Log)) {
        if ($line.StartsWith('===== ROUND_LAUNCH')) {
            $result = @{ thread = $null; completed = $false; verdict = $null }
        } elseif (-not $result.thread -and $line.Contains('"type":"thread.started"')) {
            try { $result.thread = ($line | ConvertFrom-Json).thread_id } catch { }
        } elseif ($line.StartsWith('{"type":"turn.completed"')) {
            $result.completed = $true
        } elseif ($line.StartsWith('{"type":"item.completed"') -and $line.Contains('"tool":"submit_verdict"')) {
            # Only the verdict server's own result counts; `error` items are ignored.
            try { $item = ($line | ConvertFrom-Json).item } catch { continue }
            $sc = $item.result.structured_content
            if ($item.server -eq 'verdict' -and $sc.accepted -eq $true -and $sc.verdict -in 'PROVED', 'DISPROVED') {
                $result.verdict = [pscustomobject]@{ verdict = $sc.verdict; accepted = $true; reason = $sc.reason }
            }
        }
    }
    if ($result.thread -and $result.thread -notmatch $idPattern) { $result.thread = $null }
    $result
}

# --- Launch (the proven redirection from the hand-made rounds: codex reads the prompt on stdin)
function Write-LaunchCmd([string]$Path, [string]$Marker, [string]$PromptFile, [string]$LastMessage, [string]$Log, [string]$ForkId) {
    $forkPart = if ($ForkId) { " fork $ForkId" } else { '' }
    $lines = @(
        '@echo off'
        'setlocal'
        "set CODEX_HOME=$codexHome"
        'set OPENAI_API_KEY='
        'set CODEX_API_KEY='
        "cd /d `"$work`""
        "echo.>> `"$Log`""
        "echo ===== $Marker START_LOCAL=%DATE% %TIME% =====>> `"$Log`""
        "`"$codex`" exec --profile lemmata --model $Model -c model_reasoning_effort=$Effort --cd `"$work`" --skip-git-repo-check --color never --json -o `"$LastMessage`"$forkPart - < `"$PromptFile`" >> `"$Log`" 2>&1"
        'set RC=%ERRORLEVEL%'
        "echo ROUND_EXIT_CODE=%RC% END_LOCAL=%DATE% %TIME%>> `"$Log`""
        'exit %RC%'
    )
    [IO.File]::WriteAllText($Path, ($lines -join "`r`n") + "`r`n", $utf8)
    $lines
}

# Invoke-Launch (deadline, process-tree kill, live tool-call timings) lives in launch.ps1.

# --- Webhook (never prints the key or headers) -------------------------------------
function Send-Webhook([string]$ThreadId, [string]$Status) {
    if ($DryRun) { Write-Log "dry run: would post webhook $ThreadId $Status"; return }
    if (-not (Test-Path -LiteralPath $WebhookEnv)) { Write-Log 'no webhook env file; webhook skipped'; return }
    try {
        $e = Get-Content -LiteralPath $WebhookEnv
        $u = ($e | Where-Object { $_ -like 'URL=*' } | Select-Object -First 1).Substring(4)
        $k = ($e | Where-Object { $_ -like 'KEY=*' } | Select-Object -First 1).Substring(4)
        $body = @{ threadId = $ThreadId; status = $Status; pr = '' } | ConvertTo-Json
        Invoke-RestMethod -Method Post -Uri $u -Headers @{ Authorization = "Bearer $k" } -ContentType 'application/json' -Body $body | Out-Null
        Write-Log "webhook posted ($Status)"
    } catch {
        Write-Log "webhook failed: $($_.Exception.Message)"
    }
}

# --- Resume ------------------------------------------------------------------------
$round = 1
$forkFrom = $Fork
$noProgress = 0
if ($Resume) {
    if (-not (Test-Path $runJsonl)) { throw "Nothing to resume: $runJsonl not found" }
    $all = @([IO.File]::ReadAllLines($runJsonl, $utf8) | Where-Object { $_.Trim() } |
        ForEach-Object { $_ | ConvertFrom-Json })
    $lastFinal = $all | Where-Object { $_.final } | Select-Object -Last 1
    if ($lastFinal -and $lastFinal.final -eq 'verdict') { throw 'Run already ended with a verdict' }
    $records = @($all | Where-Object { $_.round })
    $last = $records | Where-Object { $_.thread_id -and $_.failed -ne $true } | Select-Object -Last 1
    if (-not $last) { throw "No round with a thread id in $runJsonl" }
    $round = [int]$last.round + 1
    $forkFrom = $last.thread_id
    foreach ($r in $records) {
        if ($r.snapshot -and $r.snapshot.progress -eq $false) { $noProgress++ }
        elseif ($r.snapshot -and $r.snapshot.progress -eq $true) { $noProgress = 0 }
    }
    # The run's session mode: remembered from its last record unless given again.
    $mode = $records | Where-Object { $_.session_mode } | Select-Object -Last 1
    if ($mode) {
        $wasFresh = $mode.session_mode -eq 'fresh'
        $wasBrief = $mode.brief -eq $true
        if ($PSBoundParameters.ContainsKey('Fresh') -and [bool]$Fresh -ne $wasFresh) {
            Write-Log "resume override: -Fresh:$([bool]$Fresh) (run was $($mode.session_mode))"
        } else { $Fresh = [switch]$wasFresh }
        if ($PSBoundParameters.ContainsKey('Brief') -and [bool]$Brief -ne $wasBrief) {
            Write-Log "resume override: -Brief:$([bool]$Brief) (run was brief=$wasBrief)"
        } else { $Brief = [switch]$wasBrief }
        $wasStory = $mode.story_mode -eq $true
        if ($PSBoundParameters.ContainsKey('StoryMode') -and [bool]$StoryMode -ne $wasStory) {
            Write-Log "resume override: -StoryMode:$([bool]$StoryMode) (run was story_mode=$wasStory)"
        } else { $StoryMode = [switch]$wasStory }
    }
    Write-Log "resuming at round $round from thread $forkFrom ($noProgress no-progress rounds so far)"
    $null = Export-Stories 'resume'
}
$lastThread = $forkFrom  # the Learn step forks the newest thread, also in -Fresh mode
if ($Fresh) { $forkFrom = $null }

# Direct and resumed runs use the same worker allowlist and instructions as start.ps1.
if (-not $DryRun) {
    foreach ($file in 'lemmata.config.toml', 'lemmata-math.md') {
        $source = Join-Path (Join-Path $root 'lemmata\config') $file
        $installed = Join-Path $codexHome $file
        if (-not (Test-Path -LiteralPath $installed) -or
            (Get-FileHash -LiteralPath $source).Hash -ne (Get-FileHash -LiteralPath $installed).Hash) {
            Copy-Item -LiteralPath $source -Destination $installed -Force -ErrorAction Stop
            Write-Log "refreshed worker profile file $file"
        }
    }
}

# --- Loop --------------------------------------------------------------------------
$deadline = (Get-Date).AddHours($TimeCapHours)
$failures = 0
$status = $null
$lastRound = 0
Write-Log "run $Name on $Challenge (max $MaxRounds rounds, no-progress $NoProgressRounds, cap ${TimeCapHours}h, round target ${RoundTargetMinutes}m, round cap ${RoundCapHours}h, stall $StallCalls calls, $(if ($Fresh) { 'fresh' } else { 'fork' }) mode$(if ($Brief) { ', brief' })$(if ($StoryMode) { ', story mode' }))"

while (-not $status) {
    if ($round -gt $MaxRounds) { $status = 'max-rounds'; break }
    $remaining = ($deadline - (Get-Date)).TotalMilliseconds
    if ($remaining -le 0) { $status = 'time-cap'; break }
    $roundMs = [Math]::Min($RoundCapHours * 3600000, $remaining)
    $cappedByTotal = $roundMs -lt $RoundCapHours * 3600000

    $base = Join-Path $OutDir "$Name-r$round"
    $promptFile = "$base-prompt.txt"
    $launch = "$base-launch.cmd"
    $log = "$base.log"
    $timings = "$base-timings.jsonl"
    $lastMessage = "$base-last-message.txt"
    # A campaign reserves the first attempt's id before launching; retries get new ones.
    # (PowerShell names are case-insensitive: $reservedAttempt keeps the -AttemptId value.)
    $attemptId = if ($reservedAttempt) { $reservedAttempt } else { [guid]::NewGuid().ToString() }
    $reservedAttempt = $null
    $sessionMode = if ($forkFrom) { 'fork' } else { 'fresh' }

    $begin = if (-not $DryRun) { Get-Snapshot $round 'begin' $forkFrom }
    if ($begin -and $begin.verdict -and $begin.verdict.accepted -and $begin.verdict.verdict -in 'PROVED', 'DISPROVED') {
        Write-Log "already accepted $($begin.verdict.verdict) before round ${round}: $($begin.verdict.reason)"
        $status = 'verdict'; break
    }
    $promptText = Get-RoundPrompt $round
    $promptText += "`nRead whiteboard.proof_gap now. After each batch of about $StallCalls tool calls, pass the previous checkpoint and your proposed Lean statement. Use the open implication and evidence to decide whether to continue or change approach."
    if ($StoryMode) { $promptText += "$storyRequest Record attempt_id $attemptId when starting a story." }
    [IO.File]::WriteAllText($promptFile, $promptText, $utf8)
    $promptBytes = $utf8.GetByteCount($promptText)
    $cmdLines = Write-LaunchCmd $launch "ROUND_LAUNCH r$round ATTEMPT=$attemptId MODE=$sessionMode" $promptFile $lastMessage $log $forkFrom

    $lastRound = $round
    if ($DryRun) {
        Write-Log "dry run: round $round prompt $promptFile"
        Write-Log "dry run: launch $launch"
        if ($StoryMode) {
            Write-Log "dry run: story mode on: workers have separate scenarios; stories export to $(Join-Path $OutDir "$Name-stories.json") after each round"
        }
        Write-Host ($cmdLines -join "`n")
        $status = 'dry-run'
        break
    }

    $started = Get-Date
    Write-Log "round $round start$(if ($forkFrom) { " (fork $forkFrom)" } else { ' (new session)' }), cap $([Math]::Round($roundMs / 3600000, 2))h"
    $initial = Get-Json @('goals', 'gap', $Challenge)
    if ($initial) { Write-GapReport $initial 0 }
    $gapState = @{ previous = $initial.checkpoint; calls = 0; reported = 0; proc = $null; output = $null }
    $onPoll = {
        param($completed)
        if ($gapState.proc) {
            if (-not $gapState.output.IsCompleted -or -not $gapState.proc.HasExited) { return }
            try {
                if ($gapState.proc.ExitCode -eq 0) {
                    $gap = $gapState.output.Result | ConvertFrom-Json
                    $gapState.previous = $gap.checkpoint
                    Write-GapReport $gap $gapState.calls
                    $gapState.reported = $gapState.calls
                }
            } finally {
                $gapState.proc.Dispose()
                $gapState.proc = $null
            }
        }
        if ($completed - $gapState.calls -lt $StallCalls) { return }
        $gapState.calls = $completed
        # Read the board asynchronously so WSL startup and SQLite locks cannot delay
        # the 100 ms event sampler or its round deadline.
        $info = New-Object Diagnostics.ProcessStartInfo
        $info.FileName = 'wsl.exe'
        $info.Arguments = "-d $distro --cd ~ --exec .lemmata/bin/lemmata-mcp goals gap $Challenge"
        if ($gapState.previous) { $info.Arguments += " --previous $($gapState.previous)" }
        $info.UseShellExecute = $false
        $info.CreateNoWindow = $true
        $info.RedirectStandardOutput = $true
        $info.StandardOutputEncoding = [Text.Encoding]::UTF8
        $gapState.proc = [Diagnostics.Process]::Start($info)
        $gapState.output = $gapState.proc.StandardOutput.ReadToEndAsync()
    }
    try {
        $run = Invoke-Launch $launch $log $roundMs $timings $attemptId $onPoll
    } finally {
        if ($gapState.proc) {
            if (-not $gapState.proc.HasExited) { $gapState.proc.Kill() }
            $gapState.proc.Dispose()
        }
    }
    if ($run.completed_calls - $gapState.reported -ge $StallCalls) {
        $gapArgs = @('goals', 'gap', $Challenge)
        if ($gapState.previous) { $gapArgs += @('--previous', $gapState.previous) }
        $lastGap = Get-Json $gapArgs
        if ($lastGap) { Write-GapReport $lastGap $run.completed_calls }
    }
    $killed = $run.killed
    if ($killed) { Write-Log "ROUND_KILLED round $round after the time cap" }
    $exitCode = $run.exit
    $parsed = Read-RoundLog $log
    if ($parsed.thread) { $lastThread = $parsed.thread }
    $snapshot = Get-Snapshot $round 'end' $parsed.thread
    $verdict = if ($snapshot -and $snapshot.verdict) { $snapshot.verdict } else { $parsed.verdict }
    $failed = -not $killed -and $exitCode -ne 0 -and -not $parsed.completed
    # Telemetry and attempt ingestion are observations: a failure here never stops the run.
    $logWsl = "$outWsl/$Name-r$round.log"
    $timingsWsl = "$outWsl/$Name-r$round-timings.jsonl"
    $tele = Get-Json @('telemetry', $logWsl, '--timings', $timingsWsl, '--stall-calls', "$StallCalls")
    $ingest = Get-Json @('goals', 'record-attempt', $Challenge, '--round', "$round", '--log', $logWsl,
        '--attempt-id', $attemptId, '--timings', $timingsWsl, '--stall-calls', "$StallCalls")
    if (-not $tele) { Write-Log 'telemetry unavailable for this round' }
    $stories = Export-Stories "round $round"

    $record = [ordered]@{
        schema_version = 2; round = $round; challenge_id = $Challenge; attempt_id = $attemptId
        attempt = if ($tele) { $tele.attempt } else { $null }
        session_mode = $sessionMode; brief = [bool]$Brief; prompt_bytes = $promptBytes
        story_mode = [bool]$StoryMode
        stories = if ($stories) { [ordered]@{ file = "$Name-stories.json"; summaries = @($stories.stories) } } else { $null }
        thread_id = $parsed.thread; fork_from = $forkFrom; exit_code = $exitCode
        killed = $killed; turn_completed = $parsed.completed; failed = $failed
        started = $started.ToString('o'); ended = (Get-Date).ToString('o')
        round_target_minutes = $RoundTargetMinutes; round_cap_minutes = [Math]::Round($roundMs / 60000, 2)
        cutoff = if ($killed) { 'hard-cap' } else { 'exit' }; launch_elapsed_ms = $run.elapsed_ms
        over_target = $run.elapsed_ms -gt $RoundTargetMinutes * 60000
        stats = if ($tele) { $tele.stats } else { $null }
        tokens = if ($tele) { $tele.tokens } else { $null }
        ingest = $ingest
        snapshot = $snapshot; log_verdict = $parsed.verdict
    }
    [IO.File]::AppendAllText($runJsonl, (ConvertTo-Json $record -Depth 10 -Compress) + "`n", $utf8)
    $progress = if ($snapshot) { $snapshot.progress } else { $null }
    Write-Log "round $round end: exit $exitCode, killed $killed, turn.completed $($parsed.completed), thread $($parsed.thread), progress $(if ($null -eq $progress) { 'unknown' } else { $progress })$(if ($ingest -and $ingest.stalled) { ", stalled after $($ingest.calls_since_progress) calls" })"

    # An accepted verdict wins over a failed exit.
    if ($verdict -and $verdict.accepted -and $verdict.verdict -in 'PROVED', 'DISPROVED') {
        Write-Log "accepted $($verdict.verdict): $($verdict.reason)"
        $status = 'verdict'; break
    }
    if ($failed) {
        $failures++
        if ($failures -ge 2) { $status = 'failed'; break }
        Write-Log "round $round failed; retrying once"
        Send-Webhook "$Name-r$round" 'round-failed'
        continue
    }
    $failures = 0
    if ($killed -and $cappedByTotal) { $status = 'time-cap'; break }
    if ($progress -eq $true) { $noProgress = 0 }
    elseif ($progress -eq $false) { $noProgress++ }
    if ($NoProgressRounds -gt 0 -and $noProgress -ge $NoProgressRounds) { $status = 'no-progress'; break }
    if ($round -ge $MaxRounds) { $status = 'max-rounds'; break }

    Send-Webhook "$Name-r$round" 'round-done'
    if (-not $Fresh -and $parsed.thread) { $forkFrom = $parsed.thread }
    $round++
}

if (-not $DryRun) {
    [IO.File]::AppendAllText($runJsonl, (ConvertTo-Json ([ordered]@{ final = $status; last_round = $lastRound; ended = (Get-Date).ToString('o') }) -Compress) + "`n", $utf8)
}
Write-Log "stopped: $status (round $lastRound)"

# --- Learn page ----------------------------------------------------------------------
function Invoke-Learn([string]$Thread) {
    $base = Join-Path $OutDir "$Name-learn"
    $promptFile = "$base-prompt.txt"
    $launch = "$base-launch.cmd"
    $log = "$base.log"
    $md = "$base.md"
    $text = Invoke-Goals @('prompt', $Challenge, '--learn')
    if ($null -eq $text) { Write-Log 'goals prompt --learn unavailable; Learn page skipped'; return }
    [IO.File]::WriteAllText($promptFile, ($text -join "`n"), $utf8)
    $cmdLines = Write-LaunchCmd $launch 'LEARN_LAUNCH' $promptFile $md $log $Thread
    $learnArgs = @('learn', $Challenge, '--out', "$outWsl/$Name-learn.html")
    if (Test-Path -LiteralPath $runJsonl) { $learnArgs += @('--run-jsonl', "$outWsl/$Name-run.jsonl") }
    if ($DryRun) {
        Write-Log "dry run: learn prompt $promptFile"
        Write-Log "dry run: learn launch $launch$(if (-not $Thread) { ' (no thread to fork: new session)' })"
        Write-Host ($cmdLines -join "`n")
        Write-Log "dry run: would render: lemmata-mcp $($learnArgs -join ' ') --explanation $outWsl/$Name-learn.md"
        return
    }
    $remaining = ($deadline - (Get-Date)).TotalMilliseconds
    if ($Thread -and $remaining -le 0) {
        Write-Log 'learn: time cap used up; the page has no explanation'
    } elseif ($Thread) {
        # The explanation is short: cap it at one hour, the round cap or the remaining time.
        Write-Log "learn: forking $Thread for the explanation"
        Remove-Item -LiteralPath $md -ErrorAction SilentlyContinue  # never render a stale one
        $run = Invoke-Launch $launch $log ([Math]::Min([Math]::Min($RoundCapHours, 1) * 3600000, $remaining))
        Write-Log "learn: exit $($run.exit), killed $($run.killed)"
    } else {
        Write-Log 'learn: no thread to fork; the page has no explanation'
    }
    if (Test-Path -LiteralPath $md) { $learnArgs += @('--explanation', "$outWsl/$Name-learn.md") }
    $null = Export-Stories 'learn'  # the page reads the whiteboard; this refreshes the checkpoint
    if ($null -ne (Invoke-Mcp $learnArgs)) { Write-Log "Learn page: $base.html" }
    else { Write-Log 'learn: lemmata-mcp learn failed' }
}
if ($Learn -and $status -in 'verdict', 'no-progress', 'max-rounds', 'dry-run') {
    try { Invoke-Learn $lastThread } catch { Write-Log "learn failed: $($_.Exception.Message)" }
}
Send-Webhook "$Name-r$lastRound" $status
if ($status -eq 'failed') { exit 1 }
