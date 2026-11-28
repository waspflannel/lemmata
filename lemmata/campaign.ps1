<#
.SYNOPSIS
Drive a budgeted campaign (lemmata-mcp campaign) one round at a time.

.DESCRIPTION
Claims the run, then loops: `campaign next` says run / port / check / stop. A run reserves
an attempt id, launches rounds.ps1 for exactly one more round (resuming the challenge's run
files under -OutDir\<Run>), and records the round's run.jsonl. Port and check go through
`campaign advance` (lts port / lts check). Nothing here submits, pushes or opens a pull
request: publication stays `lts submit` with an explicit operator approval.

.EXAMPLE
lemmata\campaign.ps1 -Run nov -Brief
#>
param(
    [Parameter(Mandatory)][ValidatePattern('^[a-z0-9][a-z0-9_-]{0,63}$')][string]$Run,
    [string]$OutDir = (Join-Path $env:USERPROFILE 'lemmata-run\campaigns'),
    [string]$Launcher = (Join-Path $PSScriptRoot 'rounds.ps1'),
    [string]$Mcp = '.lemmata/bin/lemmata-mcp',
    [string]$Oma,
    [switch]$Brief,
    [ValidateRange(1, 100000)][int]$MaxSteps = 1000
)
$ErrorActionPreference = 'Stop'
[Console]::OutputEncoding = [Text.Encoding]::UTF8
$pins = Join-Path $PSScriptRoot 'mcp\lemmata_mcp\pins.env'
$distro = (Select-String -Path $pins -Pattern '^WSL_DISTRO=(.+)$').Matches[0].Groups[1].Value
$dir = (New-Item -ItemType Directory -Force (Join-Path $OutDir $Run)).FullName
$dirWsl = (& wsl.exe -d $distro --exec wslpath -a $dir | Select-Object -First 1)
$owner = "campaign-$([guid]::NewGuid().ToString())"

function Invoke-Campaign([string[]]$CampaignArgs) {
    $ErrorActionPreference = 'Continue'
    $out = & wsl.exe -d $distro --cd '~' --exec $Mcp campaign @CampaignArgs 2>$null
    $line = @($out | Where-Object { "$_".Trim() }) | Select-Object -Last 1
    if (-not $line) { throw "lemmata-mcp campaign $($CampaignArgs[0]) gave no output" }
    $json = $line | ConvertFrom-Json
    if ($json.error) { throw "campaign $($CampaignArgs[0]): $($json.error)" }
    $json
}

$null = Invoke-Campaign @('claim', $Run, '--owner', $owner)
Write-Host "campaign $Run claimed by $owner"
for ($step = 1; $step -le $MaxSteps; $step++) {
    $n = Invoke-Campaign @('next', $Run)
    if ($n.action -eq 'stop') { Write-Host "stop: $($n.reason)"; break }
    if ($n.action -in 'port', 'check') {
        $advanceArgs = @('advance', $Run, '--owner', $owner)
        if ($Oma) { $advanceArgs += @('--oma', $Oma) }
        $a = Invoke-Campaign $advanceArgs
        Write-Host "$($n.action) $($n.problem_id): $($a.disposition)"
        continue
    }
    $r = Invoke-Campaign @('reserve', $Run, '--owner', $owner, '--challenge', $n.challenge_id, '--round', "$($n.round)")
    $hours = [Math]::Max(0.01, $n.round_cap_s / 3600)
    $launch = @('-NoProfile', '-ExecutionPolicy', 'Bypass', '-File', $Launcher,
        '-Challenge', $n.challenge_id, '-Name', $n.name, '-MaxRounds', "$($n.round)",
        '-RoundCapHours', "$hours", '-TimeCapHours', "$hours", '-OutDir', $dir, '-AttemptId', $r.attempt_id)
    if ($n.round -gt 1) { $launch += '-Resume' }
    if ($Brief) { $launch += '-Brief' }
    Write-Host "round $($n.round) of $($n.challenge_id) (attempt $($r.attempt_id), cap $([Math]::Round($hours * 60)) min)"
    & powershell.exe @launch
    $jsonl = "$dirWsl/$($n.name)-run.jsonl"
    $rec = Invoke-Campaign @('record', $Run, '--owner', $owner, '--run-jsonl', $jsonl)
    Write-Host "recorded $($rec.recorded.Count) attempt(s)"
}
Invoke-Campaign @('status', $Run) | ConvertTo-Json -Depth 6
