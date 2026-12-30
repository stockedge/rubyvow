# Spec package integration scope

`specs install`, `specs list`, and `specs audit` accept schema 1 package manifests with an artifact digest, RBS sidecar, contract sidecar, effects sidecar, version range, provenance, verification scope, platform, and a sorted list of direct runtime dependencies. For a `.gem` artifact, validation reads the gemspec from the artifact and compares its name, version, platform, and direct runtime dependencies with the manifest. Audit rechecks the stored payload hashes and metadata.

`RubyVow::SpecPackages.contract_route(package_id:, target:, store:)` resolves a contract sidecar route only when its pinned external gem identity and target markers are present in the RBS sidecar. A resolved package route is `DYNAMIC_MONITOR_ONLY`; it exposes the lowered clauses for `RubyVow::Runtime::BoundaryMonitor`. It reports `trusted_contract.available: false` and `individual_proof.status: UNKNOWN` until independent approval and proof evidence exist. An absent target or external RBS binding reports `EXTERNAL_SPEC_MISSING`.

T37 exercises these four real dependency families using pinned artifact bytes downloaded to ignored repository-local `work/` by `tools/bootstrap_t37_gems.ps1`:

| Family | Package | Version/platform | Contract route target |
| --- | --- | --- | --- |
| Active Record | `activerecord` | `8.0.5.2`, ruby | `ActiveRecord::Base#new_record?` |
| Authorization | `pundit` | `2.5.2`, ruby | `Pundit::Authorization#pundit_user` |
| Job | `sidekiq` | `8.1.8`, ruby | `Sidekiq::Queue#size` |
| Native extension | `pg` | `1.6.2`, x64-mingw-ucrt | `PG::Connection#finished?` |

`real_families.json` records artifact SHA-256 values, platform, and direct runtime dependency declarations. The bootstrap downloads exact versioned files from RubyGems.org and verifies each digest before the tests use it. The checks catch byte changes, gem identity/platform mismatches, and dependency metadata substitutions. This is not a transitive dependency lock: dependencies are declared by name and version requirement, and their artifacts are not installed or recursively hashed by T37.

Install and audit report `trusted: false`; audit also reports `verified: false`. RBS, contract, and effect sidecars are hash-checked and required to contain data. They are not parsed into proof obligations by package audit. A sidecar that says `PROVED` does not become a verified contract route. The verified build route is a separate `build --verified` gate that requires complete independent proof evidence and source replay; the current T37 suite tests fail-closed package behavior and does not claim a successful release build.

Reproduce the T37 suite with an isolated Ruby host:

```powershell
$env:RUBYVOW_RUBY = 'C:\Ruby34-x64\bin\ruby.exe'
./tools/bootstrap_t37_gems.ps1
& $env:RUBYVOW_RUBY -Ilib test/conformance/T37_test.rb
```

Set `RUBYVOW_T37_ARTIFACT_DIR` to use an existing artifact cache. The bootstrap honors that variable and verifies the pinned hashes in either location.

The pinned `.gem` artifacts are test inputs for metadata and integrity checks and are kept outside the deliverable tree. T37 builds and installs the RubyVow gem into a temporary gem root, runs the real package CLI against all four artifacts, and resolves each external contract route through that installed gem. It executes the lowered boundary monitor with controlled callbacks to check accepted and rejected return values. It does not install the four gems' runtime dependency closures, load Active Record/Pundit/Sidekiq/pg, run a database, authorize an application request, enqueue a job, or connect to PostgreSQL. Those runtime behaviors remain outside this package route gate.
