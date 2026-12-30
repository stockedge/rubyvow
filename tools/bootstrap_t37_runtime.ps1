param(
  [string] $RubyExecutable,
  [string] $ArtifactDirectory,
  [string] $GemHome
)

$ErrorActionPreference = 'Stop'
$repositoryRoot = (Resolve-Path (Join-Path $PSScriptRoot '..')).Path
if ([string]::IsNullOrWhiteSpace($RubyExecutable)) {
  if (-not [string]::IsNullOrWhiteSpace($env:RUBYVOW_RUBY)) {
    $RubyExecutable = $env:RUBYVOW_RUBY
  } else {
    $candidate = Get-Command ruby.exe -ErrorAction SilentlyContinue
    if ($candidate) { $RubyExecutable = $candidate.Source }
  }
}
if ([string]::IsNullOrWhiteSpace($RubyExecutable) -or -not (Test-Path -LiteralPath $RubyExecutable -PathType Leaf)) {
  throw 'Set RUBYVOW_RUBY or pass -RubyExecutable to an installed Ruby 3.4 executable.'
}
if ([string]::IsNullOrWhiteSpace($ArtifactDirectory)) {
  if (-not [string]::IsNullOrWhiteSpace($env:RUBYVOW_T37_ARTIFACT_DIR)) {
    $ArtifactDirectory = $env:RUBYVOW_T37_ARTIFACT_DIR
  } else {
    $ArtifactDirectory = Join-Path $repositoryRoot 'work\rubyvow-t37-artifacts'
  }
}
if ([string]::IsNullOrWhiteSpace($GemHome)) {
  if (-not [string]::IsNullOrWhiteSpace($env:RUBYVOW_T37_GEM_HOME)) {
    $GemHome = $env:RUBYVOW_T37_GEM_HOME
  } else {
    $GemHome = Join-Path $repositoryRoot 'work\rubyvow-t37-gem-home'
  }
}
$workspaceWork = [System.IO.Path]::GetFullPath((Join-Path $repositoryRoot 'work')).TrimEnd([System.IO.Path]::DirectorySeparatorChar) + [System.IO.Path]::DirectorySeparatorChar
$resolvedGemHome = [System.IO.Path]::GetFullPath($GemHome)
if (-not $resolvedGemHome.StartsWith($workspaceWork, [System.StringComparison]::OrdinalIgnoreCase)) {
  throw "RUBYVOW_T37_GEM_HOME must stay under the repository work directory: $workspaceWork"
}
$GemHome = $resolvedGemHome

& (Join-Path $PSScriptRoot 'bootstrap_t37_gems.ps1') -ArtifactDirectory $ArtifactDirectory
if ($LASTEXITCODE -and $LASTEXITCODE -ne 0) { throw 'Pinned T37 artifact bootstrap failed.' }
New-Item -ItemType Directory -Force -Path $GemHome | Out-Null
$lockPath = Join-Path $PSScriptRoot '..\test\fixtures\spec_packages\t37_runtime_lock.json'
$lock = Get-Content -LiteralPath $lockPath -Raw | ConvertFrom-Json

$previousGemHome = $env:GEM_HOME
$previousGemPath = $env:GEM_PATH
try {
  $env:GEM_HOME = $GemHome
  $env:GEM_PATH = $GemHome
  $rubyPlatform = (& $RubyExecutable -e 'require "rubygems"; require "rbconfig"; puts [Gem::Platform.local.to_s, RbConfig::CONFIG.fetch("ruby_version")].join("/")').Trim()
  if ($LASTEXITCODE -ne 0) { throw 'Could not resolve the selected Ruby platform.' }
  $extensionRoot = Join-Path (Join-Path $GemHome 'extensions') $rubyPlatform
  foreach ($package in $lock.packages) {
    $artifactPath = Join-Path $ArtifactDirectory $package.artifact
    $actual = (Get-FileHash -LiteralPath $artifactPath -Algorithm SHA256).Hash.ToLowerInvariant()
    if ($actual -ne $package.sha256) { throw "Pinned artifact mismatch: $($package.artifact)" }
    $platformSuffix = if ($package.platform -eq 'ruby') { '' } else { "-$($package.platform)" }
    $installedSpec = Join-Path $GemHome "specifications\$($package.name)-$($package.version)$platformSuffix.gemspec"
    $needsNativeRepair = $false
    if (Test-Path -LiteralPath $installedSpec -PathType Leaf) {
      if ($package.name -in @('bigdecimal', 'json')) {
        $extensionMarker = Join-Path (Join-Path $extensionRoot "$($package.name)-$($package.version)") 'gem.build_complete'
        $needsNativeRepair = -not (Test-Path -LiteralPath $extensionMarker -PathType Leaf)
      }
      if (-not $needsNativeRepair) { continue }
    }
    $installArguments = @('-S', 'gem', 'install', '--local', $artifactPath, '--install-dir', $GemHome, '--no-document', '--ignore-dependencies')
    if ($needsNativeRepair) { $installArguments += '--force' }
    & $RubyExecutable @installArguments
    if ($LASTEXITCODE -ne 0) { throw "Local isolated gem installation failed: $($package.artifact)" }
  }

  $verify = @'
require "rubygems"
require "rubygems/package"
require "json"
require "set"
lock_path, artifact_dir = ARGV
lock = JSON.parse(File.read(lock_path))
locked = lock.fetch("packages").to_h { |item| [item.fetch("name"), item] }
artifact_specs = {}
lock.fetch("packages").each do |item|
  spec = Gem::Specification.find_by_name(item.fetch("name"), "= #{item.fetch('version')}")
  abort "installed gem platform mismatch: #{item['name']}" unless spec.platform.to_s == item.fetch("platform")
  package = Gem::Package.new(File.join(artifact_dir, item.fetch("artifact"))).spec
  abort "installed gem artifact metadata mismatch: #{item['name']}" unless package.name == spec.name && package.version == spec.version && package.platform == spec.platform
  artifact_specs[item.fetch("name")] = package
end
%w[active_model active_record/version active_record/type/text pundit sidekiq sidekiq/capsule pg].each do |library|
  require library
end
abort "PG native extension is unavailable" unless PG.library_version.positive?
reachable = Set.new(lock.fetch("packages").select { |item| item.fetch("role") == "family" }.map { |item| item.fetch("name") })
pending = reachable.to_a
until pending.empty?
  name = pending.pop
  artifact_specs.fetch(name).runtime_dependencies.each do |dependency|
    item = locked[dependency.name]
    abort "runtime dependency is missing from lock: #{name} -> #{dependency.name}" unless item
    version = Gem::Version.new(item.fetch("version"))
    abort "locked runtime dependency is incompatible: #{name} -> #{dependency.name} #{dependency.requirement}" unless dependency.requirement.satisfied_by?(version)
    unless reachable.include?(dependency.name)
      reachable << dependency.name
      pending << dependency.name
    end
  end
end
extra = locked.keys - reachable.to_a
abort "lock contains packages outside the dependency closure: #{extra.join(', ')}" unless extra.empty?
puts "Verified #{lock.fetch('packages').length} pinned packages in isolated GEM_HOME=#{Gem.dir}"
'@
  & $RubyExecutable -e $verify $lockPath $ArtifactDirectory
  if ($LASTEXITCODE -ne 0) { throw 'T37 isolated gem-home verification failed.' }
} finally {
  $env:GEM_HOME = $previousGemHome
  $env:GEM_PATH = $previousGemPath
}
