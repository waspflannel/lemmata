<#
.SYNOPSIS
Invoke-Launch: run one round launch file with a hard deadline, timing MCP tool calls live.

Dot-sourced by rounds.ps1 (and campaign.ps1). While the launch runs, the log is read
incrementally from its size at launch (byte offsets, partial UTF-8 lines buffered until their
newline) every 100 ms. Each completed `item.started` / `item.completed` line of an
`mcp_tool_call` gets a runner-observed timestamp (UTC and a monotonic clock) written to the
timings sidecar, keyed by attempt id, item id and phase. Arguments and results are never
copied: the sidecar holds ids and clocks only. Historical logs are never re-timestamped.
#>

$script:launchUtf8 = New-Object Text.UTF8Encoding($false)
$script:ToolLine = [regex]'^\{"type":"item\.(started|completed)","item":\{"id":"([\w.-]{1,64})","type":"mcp_tool_call"'

function Write-Timing([string]$Timings, [string]$AttemptId, [string]$Id, [string]$Phase, [Diagnostics.Stopwatch]$Clock) {
    if (-not $Timings) { return }
    $utc = [DateTime]::UtcNow.ToString('o')
    $ms = [Math]::Round($Clock.Elapsed.TotalMilliseconds, 1).ToString([Globalization.CultureInfo]::InvariantCulture)
    $line = "{`"a`":`"$AttemptId`",`"id`":`"$Id`",`"p`":`"$Phase`",`"utc`":`"$utc`",`"ms`":$ms,`"res_ms`":100}"
    [IO.File]::AppendAllText($Timings, "$line`n", $script:launchUtf8)
}

# Reads bytes appended since $State.offset; complete lines are timestamped now. With $Drain
# the unterminated tail counts as a line (EOF).
function Read-LaunchLines([hashtable]$State, [string]$Log, [switch]$Drain) {
    if (-not (Test-Path -LiteralPath $Log)) { return }
    $fs = $null
    try {
        $fs = [IO.File]::Open($Log, 'Open', 'Read', 'ReadWrite, Delete')
        if ($fs.Length -gt $State.offset) {
            $null = $fs.Seek($State.offset, 'Begin')
            $chunk = New-Object byte[] ($fs.Length - $State.offset)
            $n = $fs.Read($chunk, 0, $chunk.Length)
            $State.offset += $n
            $State.buffer.Write($chunk, 0, $n)
        }
    } catch {
        return  # transient sharing violation: the next poll reads the same bytes
    } finally {
        if ($fs) { $fs.Dispose() }
    }
    $bytes = $State.buffer.ToArray()
    $cut = [Array]::LastIndexOf($bytes, [byte]10)
    if ($Drain) { $cut = $bytes.Length - 1 }
    if ($cut -lt 0) { return }
    $text = $script:launchUtf8.GetString($bytes, 0, $cut + 1)
    $State.buffer.SetLength(0)
    if ($cut + 1 -lt $bytes.Length) { $State.buffer.Write($bytes, $cut + 1, $bytes.Length - $cut - 1) }
    foreach ($line in $text.Split("`n")) {
        $m = $script:ToolLine.Match($line)
        if ($m.Success) {
            Write-Timing $State.timings $State.attempt $m.Groups[2].Value $m.Groups[1].Value $State.clock
            if ($m.Groups[1].Value -eq 'completed') { $State.completed++ }
        }
    }
}

# Runs a launch file for at most $Ms milliseconds. OnPoll receives the completed
# tool count and must return without waiting for external work.
function Invoke-Launch([string]$Launch, [string]$Log, [double]$Ms, [string]$Timings, [string]$AttemptId,
                       [scriptblock]$OnPoll) {
    $state = @{
        offset = if (Test-Path -LiteralPath $Log) { (Get-Item -LiteralPath $Log).Length } else { 0 }
        buffer = New-Object IO.MemoryStream
        clock = [Diagnostics.Stopwatch]::StartNew()
        timings = $Timings
        attempt = $AttemptId
        completed = 0
    }
    $proc = Start-Process cmd.exe -ArgumentList '/c', "`"$Launch`"" -PassThru -NoNewWindow
    $null = $proc.Handle  # PS 5.1 needs the handle cached for ExitCode
    Write-Timing $Timings $AttemptId 'launch' 'started' $state.clock
    $killed = $false
    try {
        # 100 ms slices: the sampling resolution of the timings, and Ctrl+C stays responsive.
        $end = (Get-Date).AddMilliseconds($Ms)
        while ($true) {
            $exited = $proc.WaitForExit(100)
            Read-LaunchLines $state $Log
            if ($exited) { break }
            if ($OnPoll) {
                try { & $OnPoll $state.completed } catch { Write-Warning "Proof-gap monitor: $_" }
            }
            if ((Get-Date) -ge $end) {
                & taskkill.exe /PID $proc.Id /T /F | Out-Null
                $proc.WaitForExit()
                $killed = $true
                break
            }
        }
    } finally {
        # Ctrl+C or an error in the runner must not leave codex running.
        if (-not $proc.HasExited) { & taskkill.exe /PID $proc.Id /T /F | Out-Null }
        Read-LaunchLines $state $Log -Drain
        Write-Timing $Timings $AttemptId 'launch' 'completed' $state.clock
    }
    # Killed MCP children (wsl.exe) hold the inherited log handle for a few seconds.
    for ($i = 0; $i -lt 30; $i++) {
        try { [IO.File]::Open($Log, 'OpenOrCreate', 'ReadWrite', 'None').Dispose(); break } catch { Start-Sleep 1 }
    }
    if ($killed) { [IO.File]::AppendAllText($Log, "ROUND_KILLED $((Get-Date).ToString('o'))`r`n", $script:launchUtf8) }
    @{ exit = $proc.ExitCode; killed = $killed; completed_calls = $state.completed; elapsed_ms = [Math]::Round($state.clock.Elapsed.TotalMilliseconds) }
}
