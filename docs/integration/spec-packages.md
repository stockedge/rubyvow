# Spec package integration scope

`specs install`, `specs list`, and `specs audit` accept schema 1 package manifests with an artifact digest, RBS sidecar, contract sidecar, effects sidecar, version range, provenance, verification scope, platform, and a sorted list of direct runtime dependencies. For a `.gem` artifact, validation reads the gemspec from the artifact and compares its name, version, platform, and direct runtime dependencies with the manifest. Audit rechecks the stored payload hashes and metadata. Installed packages also have a local `manifest.lock` containing the canonical manifest digest. It detects inconsistency between that manifest and the lock during reads and audit; it is not an authenticated signature, does not authenticate source or provenance, and cannot protect against replacing both files.

Package metadata cannot approve itself: `trusted` and `approved`, when present in source manifests, must be exactly `false`; installed manifests must contain both as `false`. Verification scope must be a nonempty list of unique, nonblank strings, provenance must contain nonblank string keys and values, and an optional source `package_id` must equal the gem name and version identity. Old package directories without `manifest.lock` are not migrated or grandfathered. Reinstall the original manifest and its payload files into a fresh store to create the lock. There is no automatic trust approval in install, list, or audit.

`RubyVow::SpecPackages.contract_route(package_id:, target:, store:)` resolves a contract sidecar route only when its pinned external gem identity, target marker, and exact method-kind signature are present in the RBS sidecar. A resolved package route is `DYNAMIC_MONITOR_ONLY`; it exposes the lowered clauses for `RubyVow::Runtime::BoundaryMonitor`. It reports `trusted_contract.available: false` and `individual_proof.status: UNKNOWN` until separate trust approval and proof evidence exist. An absent target, version binding, or RBS signature reports `EXTERNAL_SPEC_MISSING`.

T37 exercises these four real dependency families using pinned artifact bytes downloaded to ignored repository-local `work/` by `tools/bootstrap_t37_gems.ps1`:

| Family | Package | Version/platform | Contract route target |
| --- | --- | --- | --- |
| Active Record | `activerecord` | `8.0.5.2`, ruby | `ActiveRecord::Type::Text#type` |
| Authorization | `pundit` | `2.5.2`, ruby | `Pundit::Authorization#pundit_user` |
| Job | `sidekiq` | `8.1.8`, ruby | `Sidekiq::Config#concurrency` |
| Native extension | `pg` | `1.6.2`, x64-mingw-ucrt | `PG.library_version` |

The `PG.library_version` route is a singleton method. Its RBS sidecar declares `module PG` with the exact line `def self.library_version: () -> Integer`; `def library_version:` would describe an instance method and is rejected for this target. The route fixture is authored for this integration test and is not an upstream-maintained pg signature.

`real_families.json` records artifact SHA-256 values, platform, and direct runtime dependency declarations. `t37_runtime_lock.json` pins 23 exact artifacts, including the four family gems, Sidekiq's Redis client, and their resolved Rails/Sidekiq support gem closure. The bootstrap checks every artifact digest and installs only into ignored repository-local `work/rubyvow-t37-gem-home`. The RBS route sidecars are T37-authored test fixtures bound to real package identities and API targets; they are not upstream-maintained signatures. The checks catch byte changes, gem identity/platform mismatches, and dependency metadata substitutions.

Install and audit report `trusted: false`; audit also reports `verified: false`. RBS, contract, and effect sidecars are hash-checked and required to contain data. They are not parsed into proof obligations by package audit. A sidecar that says `PROVED` does not become a verified contract route. The verified build route is a separate `build --verified` gate that requires complete independent proof evidence and source replay; package checks and the current T37 tests do not establish that gate or claim a successful release build.

Reproduce the T37 suite with an isolated Ruby host:

```powershell
$env:RUBYVOW_RUBY = 'C:\Ruby34-x64\bin\ruby.exe'
./tools/bootstrap_t37_runtime.ps1
& $env:RUBYVOW_RUBY -Ilib test/conformance/T37_test.rb
```

The runtime bootstrap honors `RUBYVOW_T37_ARTIFACT_DIR` and `RUBYVOW_T37_GEM_HOME`. It verifies all 23 hashes, installs into the isolated gem home, and checks each installed gem's version and platform against the lock. Acceptance preflight checks every artifact hash and every expected installed gem directory; a partial download cache or artifact-only cache is unsupported. Once bootstrap has populated the workspace cache, the T37 command runs offline and sets `GEM_HOME` and `GEM_PATH` to that isolated install.

The pinned `.gem` artifacts are test inputs for metadata and integrity checks and are kept under ignored workspace `work/`. T37 builds and installs the RubyVow gem into a temporary gem root, runs the real package CLI against all four family artifacts, and resolves each external contract route through that installed gem. In a subprocess, it loads the pinned family package trees from the isolated gem home and calls `ActiveRecord::Type::Text#type`, `Pundit::Authorization#pundit_user` on a fixture controller, `Sidekiq::Config#concurrency`, and `PG.library_version`. Each returned value passes through its route monitor and a distinct invalid result is rejected. The probes do not connect to Redis or PostgreSQL and do not run an application request. The runtime lock includes the resolved support packages for ActiveModel/ActiveSupport, timeout, Redis client, connection pool, Rack, JSON, logging, internationalization, timezone, and their transitive runtime dependencies.
