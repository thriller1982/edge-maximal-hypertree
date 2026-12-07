# Requires PowerShell 7 and Lean 4.14.0. Always uses a fresh output directory.
[CmdletBinding()]
param(
    [switch]$Clean,
    [string]$PythonExe
)
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
if ($PSVersionTable.PSVersion.Major -lt 7) { throw 'PowerShell 7+ is required.' }
$root = [System.IO.Path]::GetFullPath($PSScriptRoot)
$activate = Join-Path (Split-Path -Parent $root) 'Enter-Lean.ps1'
$originalPath = $env:PATH
$work = [System.IO.Path]::GetFullPath((Join-Path $root ('.verify-win-' + [Guid]::NewGuid().ToString('N'))))
$ownsWork = $false
try {
    if (Test-Path -LiteralPath $activate -PathType Leaf) { . $activate }
    $lean = (Get-Command lean -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
    if ((Split-Path -Parent $work) -ne $root -or (Test-Path -LiteralPath $work)) {
        throw 'Unexpected temporary directory; refusing to build.'
    }
    [void] (New-Item -ItemType Directory -Path $work)
    $ownsWork = $true
    if ($PythonExe) {
        $python = (Get-Item -LiteralPath $PythonExe -ErrorAction Stop).FullName
    } else {
        $archive = Join-Path $root 'runtime/python-3.12.10-embed-amd64.zip'
        $expected = '4acbed6dd1c744b0376e3b1cf57ce906f9dc9e95e68824584c8099a63025a3c3'
        if ((Get-FileHash -LiteralPath $archive -Algorithm SHA256).Hash -ne $expected) {
            throw 'Bundled CPython SHA256 mismatch.'
        }
        $runtime = Join-Path $work 'python'
        [System.IO.Compression.ZipFile]::ExtractToDirectory($archive, $runtime)
        $python = Join-Path $runtime 'python.exe'
    }
    $out = Join-Path $work 'lean'
    [void] (New-Item -ItemType Directory -Path $out)
    & $python -B -X utf8 (Join-Path $root 'tests/windows_verify.py') $lean $out
    if ($LASTEXITCODE -ne 0) { throw "Verification failed (exit $LASTEXITCODE)." }
} finally {
    $env:PATH = $originalPath
    if ($ownsWork -and (Test-Path -LiteralPath $work)) {
        $resolved = (Resolve-Path -LiteralPath $work).ProviderPath
        if ((Split-Path -Parent $resolved) -ne $root -or
            (Split-Path -Leaf $resolved) -notmatch '^\.verify-win-[0-9a-f]{32}$' -or
            ((Get-Item -LiteralPath $resolved).Attributes -band [System.IO.FileAttributes]::ReparsePoint)) {
            throw "Refusing to remove unexpected temporary path: $resolved"
        }
        Remove-Item -LiteralPath $resolved -Recurse -Force
    }
}
