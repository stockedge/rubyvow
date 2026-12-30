param(
  [string] $ArtifactDirectory
)

$ErrorActionPreference = 'Stop'
if ([string]::IsNullOrWhiteSpace($ArtifactDirectory)) {
  if (-not [string]::IsNullOrWhiteSpace($env:RUBYVOW_T37_ARTIFACT_DIR)) {
    $ArtifactDirectory = $env:RUBYVOW_T37_ARTIFACT_DIR
  } else {
    $ArtifactDirectory = Join-Path (Resolve-Path (Join-Path $PSScriptRoot '..')).Path 'work\rubyvow-t37-artifacts'
  }
}
$lockPath = Join-Path $PSScriptRoot '..\test\fixtures\spec_packages\t37_runtime_lock.json'
$lock = Get-Content -LiteralPath $lockPath -Raw | ConvertFrom-Json
$pins = @($lock.packages | ForEach-Object { @{ Name = $_.artifact; Sha256 = $_.sha256 } })

New-Item -ItemType Directory -Force -Path $ArtifactDirectory | Out-Null
foreach ($pin in $pins) {
  $destination = Join-Path $ArtifactDirectory $pin.Name
  if (Test-Path -LiteralPath $destination) {
    $current = (Get-FileHash -LiteralPath $destination -Algorithm SHA256).Hash.ToLowerInvariant()
    if ($current -eq $pin.Sha256) { continue }
  }
  $temporary = "$destination.download-$PID"
  try {
    Invoke-WebRequest -Uri "https://rubygems.org/downloads/$($pin.Name)" -OutFile $temporary
    $actual = (Get-FileHash -LiteralPath $temporary -Algorithm SHA256).Hash.ToLowerInvariant()
    if ($actual -ne $pin.Sha256) { throw "SHA-256 mismatch for $($pin.Name): $actual" }
    Move-Item -LiteralPath $temporary -Destination $destination -Force
  } finally {
    if (Test-Path -LiteralPath $temporary) { Remove-Item -LiteralPath $temporary -Force }
  }
}

foreach ($pin in $pins) {
  $actual = (Get-FileHash -LiteralPath (Join-Path $ArtifactDirectory $pin.Name) -Algorithm SHA256).Hash.ToLowerInvariant()
  if ($actual -ne $pin.Sha256) { throw "SHA-256 verification failed for $($pin.Name)" }
}
Write-Output "Verified $($pins.Count) pinned RubyGems artifacts in $ArtifactDirectory"
