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
$pins = @(
  @{ Name = 'activerecord-8.0.5.2.gem'; Sha256 = 'f2abc9288493a2ca9617a2287c229daad425d2eeb74f44027a8cdb3b46055d14' },
  @{ Name = 'pundit-2.5.2.gem'; Sha256 = 'e374152baa24f90b630428293faf4b4c5468fc3cc010165f7d8fcb44ce108bbd' },
  @{ Name = 'sidekiq-8.1.8.gem'; Sha256 = '27cde03db00d3b683b75225733a37f9b6537ef8067e7b377e216e553d21f9104' },
  @{ Name = 'redis-client-0.29.0.gem'; Sha256 = '0c65bf1f8f6dca22063ddb085c0bb2054feef6f03a84869f4161b18a9a15bea3' },
  @{ Name = 'pg-1.6.2-x64-mingw-ucrt.gem'; Sha256 = '6952fb74f2289630da5bf2d5454d51195d40862675c5017db02b1c0ac9e92e09' }
)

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
