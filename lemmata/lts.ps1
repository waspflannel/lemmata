<#
.SYNOPSIS
Forward `lemmata-mcp lts ...` (port, check, submit and the catalog commands) to WSL.

Windows paths given to --skeleton, --adapter, --oma and --fc are converted with wslpath;
stdout and the exit code come back unchanged. submit stops at ready_for_approval unless
--approve-pr <port sha256> is given explicitly.

.EXAMPLE
lemmata\lts.ps1 port OeisA100800.conjecture --skeleton C:\work\skeleton.lean
#>
$ErrorActionPreference = 'Stop'
[Console]::OutputEncoding = [Text.Encoding]::UTF8
$pins = Join-Path $PSScriptRoot 'mcp\lemmata_mcp\pins.env'
$distro = (Select-String -Path $pins -Pattern '^WSL_DISTRO=(.+)$').Matches[0].Groups[1].Value
$forward = @()
for ($i = 0; $i -lt $args.Count; $i++) {
    $a = [string]$args[$i]
    $forward += $a
    if ($a -in '--skeleton', '--adapter', '--oma', '--fc' -and $i + 1 -lt $args.Count) {
        $i++
        $value = [string]$args[$i]
        if ($value -match '^[A-Za-z]:\\' -or (Test-Path -LiteralPath $value)) {
            $value = (& wsl.exe -d $distro --exec wslpath -a ((Resolve-Path -LiteralPath $value).Path) | Select-Object -First 1)
        }
        $forward += $value
    }
}
& wsl.exe -d $distro --cd '~' --exec .lemmata/bin/lemmata-mcp lts @forward
exit $LASTEXITCODE
