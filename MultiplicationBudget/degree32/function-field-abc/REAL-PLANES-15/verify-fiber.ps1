# PowerShell 7, Python with python-flint. Run in a fresh pwsh process.
param([string]$Python = 'python', [ValidateRange(1,16)][int]$Threads = 4)
$ErrorActionPreference = 'Stop'
$polar = Join-Path $PSScriptRoot '../J44AA/verify-joint-polar.py'
$hash = Get-FileHash -Algorithm SHA256 -LiteralPath $polar
if ($hash.Hash -ne '802268872384A39C9C636BF90928FC66A7209AB6CBA06E8B7D91712C6A6E8FEE') {
    throw 'unexpected J44AA source'
}
Add-Type -Path (Join-Path $PSScriptRoot 'FiberRank.cs') -CompilerOptions '/optimize+'
$rows = & $Python -B (Join-Path $PSScriptRoot 'plane-data.py')
if ($LASTEXITCODE -ne 0) { throw 'weighted Jacobian export failed' }
[FiberRank]::Verify(($rows -join [Environment]::NewLine), $Threads)
