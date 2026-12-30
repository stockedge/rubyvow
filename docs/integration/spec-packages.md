# Spec package integration scope

`specs install`, `specs list`, and `specs audit` accept schema 1 package manifests with an artifact digest, RBS sidecar, contract sidecar, effects sidecar, version range, provenance, verification scope, platform, and a sorted list of direct runtime dependencies. For a `.gem` artifact, validation reads the gemspec from the artifact and compares its name, version, platform, and direct runtime dependencies with the manifest. Audit rechecks the stored payload hashes and metadata.

T37 exercises these four real dependency families using pinned artifact bytes downloaded to ignored repository-local `work/` by `tools/bootstrap_t37_gems.ps1`:

| Family | Package | Version/platform | Artifact source |
| --- | --- | --- | --- |
| Active Record | `activerecord` | `8.0.5.2`, ruby | RubyGems.org |
| Authorization | `pundit` | `2.5.2`, ruby | RubyGems.org |
| Job | `sidekiq` | `8.1.8`, ruby | RubyGems.org |
| Native extension | `pg` | `1.6.2`, x64-mingw-ucrt | RubyGems.org |

`real_families.json` records artifact SHA-256 values, platform, and direct runtime dependency declarations. The bootstrap downloads exact versioned files from RubyGems.org and verifies each digest before the tests use it. The checks catch byte changes, gem identity/platform mismatches, and dependency metadata substitutions. This is not a transitive dependency lock: dependencies are declared by name and version requirement, and their artifacts are not installed or recursively hashed by T37.

Install and audit report `trusted: false`; audit also reports `verified: false`. RBS, contract, and effect sidecars are hash-checked and required to contain data. They are not parsed into proof obligations by package audit. A sidecar that says `PROVED` does not become a verified contract route. The verified build route is a separate `build --verified` gate that requires complete independent proof evidence and source replay; the current T37 suite tests fail-closed package behavior and does not claim a successful release build.

Reproduce the T37 suite with an isolated Ruby host:

```powershell
$env:RUBYVOW_RUBY = 'C:\Ruby34-x64\bin\ruby.exe'
./tools/bootstrap_t37_gems.ps1
& $env:RUBYVOW_RUBY -Ilib test/conformance/T37_test.rb
```

Set `RUBYVOW_T37_ARTIFACT_DIR` to use an existing artifact cache. The bootstrap honors that variable and verifies the pinned hashes in either location.

The pinned `.gem` artifacts are test inputs for metadata and integrity checks and are kept outside the deliverable tree. T37 does not install their runtime dependencies, load the gems, run an Active Record database, authorize a request through Pundit, enqueue a Sidekiq job, or connect through `pg`.
