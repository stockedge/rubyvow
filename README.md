# RubyVow

RubyVow is an early, fail closed Ruby contract checker. It currently exposes a gem and command line shell, schema 3 evidence validation, and a resumable milestone ledger. The gem uses an internal `0` packaging placeholder.

The gem requires Ruby 3.3 or later, where Prism is available as a default gem. There is no assigned public gem or product release version; gem metadata uses the internal placeholder `0`.

RBS support is optional. Install the `rbs` gem when using type signatures; RubyVow refuses an RBS-backed check with `RBS_UNAVAILABLE` when it is missing. For a checked `Thing.rbv`, an adjacent `Thing.rbs` is loaded as type input and bound into the evidence input manifest. RBS types must agree with RubyVow's typed method declarations; they do not supply contracts, effects, or proofs.

## Install locally

```sh
gem build rubyvow.gemspec --output work/rubyvow.gem
gem install --local work/rubyvow.gem --install-dir work/gem-home
```

## Commands

`init` creates `rubyvow_example.rbv` in an existing destination directory, defaulting to the current directory, and never overwrites an existing file. You can pass the generated example to `check`. An `SMT_VALID` result still has exit code 3, even with pinned tools, because only complete independently checked proof evidence satisfies `check`.

```sh
bin/rubyvow init . --format json
bin/rubyvow check rubyvow_example.rbv
```

```sh
bin/rubyvow check path/to/file.rb --format json
bin/rubyvow effects path/to/file.rb --manifest path/to/effects.json --format json
bin/rubyvow spec-diff old.rbv new.rbv --format json
bin/rubyvow pbt property.json --seed 17 --runs 200 --format json
bin/rubyvow counterexample artifacts/property-report.json --format json
bin/rubyvow model-check finite-model.json --format json
bin/rubyvow synthesize examples.json --format json
bin/rubyvow prove-equivalent before.rb after.rb --left-target Rule.call --right-target Rule.call --format json
bin/rubyvow proof-report examples/verified_withdraw.rbv --format json > work/verified-withdraw-proof.json
bin/rubyvow build --verified --evidence work/verified-withdraw-proof.json --manifest work/verified-withdraw-build.json --output work/staged-source --format json
bin/agent-status --format json
bin/agent-next --target full-spec
bin/plan-check --format json
ruby tools/verify_v01_capture.rb --capture
bin/acceptance --all --target full-spec --output artifacts/final.json
bin/replay-evidence --input artifacts/final.json --clean
```

`full-spec` selects the internal work plan. Local gem builds are for validation only.

`pbt`, `counterexample`, `model-check`, `synthesize`, `repair`, and `prove-equivalent` are command-line entry points. Their JSON inputs and status limits are documented in [CLI property commands](docs/cli-property-commands.md). Sampled PBT results are `TESTED` and finite model results are `BOUNDED`. Neither can satisfy `verify`. Candidate synthesis and repair do not approve or edit source. `build --verified` remains a separate protected T48 gate.

RV24 contract candidates can also be generated from an `.rbv` file with `bin/rubyvow synthesize FILE.rbv --target Class.method`. To propose a repair from saved counterexamples, run `bin/rubyvow verify --repair FILE.rbv --target Class.method --counterexamples FILE.json`. `--max-candidates N` sets the search budget. `--pins FILE.json` is available for repair and binds named inputs by SHA-256. These commands do not overwrite source or approve a candidate. An unapproved candidate result exits 3, a proven counterexample exits 1, malformed input exits 2, and an internal failure exits 4. The earlier JSON-manifest forms of `synthesize` and `repair` remain available.

Counterexamples are a JSON array of string-keyed input objects. Pins are a JSON object whose keys identify inputs and whose values contain a path and digest:

```json
[
  { "balance": 100, "amount": 30 }
]
```

```json
{
  "source": {
    "path": "examples/verified_withdraw.rbv",
    "sha256": "<64 lowercase hexadecimal characters>"
  }
}
```

For example, `bin/rubyvow verify --repair examples/verified_withdraw.rbv --target AccountMath.withdraw --counterexamples work/counterexamples.json --pins work/pins.json --format json` can return `PROPOSED_REPAIR` with exit code 3. That report contains an isolated diff and `approved: false`. A human must review and apply any change. `--pins` is rejected by `synthesize`.

`resources FILE.rbv --manifest ALLOW.json` analyzes a single flat RubyVow 2.0 verified method for a bounded linear-resource subset. The JSON object must list `allowed_operations`, such as `{"allowed_operations":["Handles.close","Handles.write"]}`. Only static constant-receiver calls named by that list are executable; branch/loop/block/ensure syntax, dynamic calls, and unsupported returns report `UNKNOWN`. The command returns `TESTED` for the finite structural path it lowered; it does not establish general Ruby ownership semantics.

`proof-report` writes a separate schema-3 source proof report for the supported integer-expression and Bool-expression contract subsets. The generated Lean theorem is checked by Lean and bound to the selected source shape, contract, generated Ruby, and typed K proof domain. This does not establish RV37’s specification-wide soundness theorem: supported expressions, value types, control flow, and source-bridge shapes are restricted. A proof result does not imply that every Ruby program or every contract form is covered. The report itself has `promotion_eligible: false`. `build --verified` validates that report, a trusted source manifest, and a separately pinned external approval before staging a source copy. An acceptance aggregate such as `artifacts/final.json` is not a source proof report. Incomplete evidence exits 3; inconsistent evidence exits 4. The requested output directory must not already exist.

For a slow local Lean run, `RUBYVOW_LEAN_TIMEOUT_SECONDS` can raise the per-check timeout from its default 90 seconds up to 600 seconds. The selected duration and whether it came from the default, environment, or an explicit API option are recorded in the proof report. A timeout remains `UNKNOWN`; a longer timeout does not change the proof boundary.

The work plan includes each specification requirement, acceptance criteria, dependencies, and evidence requirements. `bin/plan-check` checks its exact ID inventory, dependency graph, completion evidence, and state snapshot in `WORK_LEDGER.md`. The pull-request CI scaffold and its external trust limits are described in [plan validation and CI](docs/plan-validation-ci.md).

Solver-backed suites use `RUBYVOW_Z3` when explicitly set in the environment. RubyLemma conformance uses `RUBYLEMMA_ROOT` only when explicitly set; the checkout must match the pinned revision and have a clean worktree. The runner does not search for binaries or checkouts on the user's behalf. If a solver result conflicts with an independently replayed counterexample, the CLI exits 4 and records a persistent quarantine for that solver command and binary digest under `.rubyvow/`; subsequent solver calls for that binary return `UNKNOWN` until the local quarantine is reviewed and cleared.

Exit values follow RV12: 0 means the requested proof gate passed, 1 means a checked violation, 2 means bad input/configuration, 3 means unknown/unsupported/stale/incomplete, and 4 means an internal inconsistency. Empty targets and incomplete evidence cannot pass. `PROVED` requires independent checker provenance, Lean kernel checking, no assumptions, and complete obligation coverage. SMT solver output alone is `SMT_VALID`, never `PROVED`.

The `effects` command reads effect rows from a verified `.rbv` method, an adjacent `.rbvs` sidecar, or a Ruby `@vow` comment contract. A `yields once`, `yields at_most_once`, or `yields many` row also reports bounded yield counts, including normal, exceptional, and nonlocal exits. A checked yield-count violation exits 1 even when other effect analysis is incomplete; unknown yield behavior remains unknown and never closes the block effects. The `nondeterministic` clause explicitly permits wall clock or random reads. Manifests can set `declared_effects.nondeterministic` to `true`, and it defaults to `false`. This does not waive explicit `reads wall_time` or `reads random` bounds. Use `--manifest` to supply external call contracts. When a source declaration is present, a manifest may omit `declared_effects` or repeat the matching bound. A manifest with `target`, `declared_effects`, and `external_effects` remains supported for ordinary Ruby files without source contracts. A checked effect violation exits 1, invalid input exits 2, and incomplete or conditional analysis exits 3. The analysis does not prove a method postcondition.

## Current scope

The Ruby source parser and soundness kernel are incomplete. Acceptance suites that have not been implemented report `UNSUPPORTED`, exit 3, and are not counted as successful. `cli`, `core`, `integration`, and any landed `TNN` conformance suite run concrete Ruby tests and report `TESTED`; these results never become proof status. T14 and T15 provide selected typed-input parity and V01 evidence-tool checks, but do not complete RV03 or V01 acceptance. V14 and V15 have focused finite-collection and loop/lemma tests; these do not establish arbitrary source-level collection or loop semantics. T40 source proof helpers check a restricted structural bridge and bounded fixture scenarios; T40 acceptance still requires a separate signed installed-gem receipt binding named tests and A-D scenario evidence. T48 and T54 acceptance additionally require an externally pinned signed T54 protected receipt whose source, candidate, toolchain, and complete suite inventory match the checkout; the tool reruns the selected suite after verification. Local candidate reports and test-only keys do not satisfy these gates. A clean replay reruns supported suites before checking completeness. Final proof replay also requires an independent source inventory, exact source/report digests, an independently checked proof report for every source, and complete suite evidence. The implemented boundary checks cover empty obligations, missing evidence, SMT-only claims, producer promotion, counterexamples, omitted/duplicated targets and claims, and incomplete ledger evidence.

Acceptance totals separate observed test cases from unexecuted gates. Each registered T gate counts as one planned gate; supported suites report actual runs, while unsupported suites report an unexecuted gate. Named suites without an implemented test harness have unknown test counts, which are not invented. A passing conformance suite is `TESTED` evidence and does not by itself complete its specification gate.

`rubyvow lsp` exposes stdio JSON-RPC document open/change/close, UTF-16 diagnostics for `.rb`, `.rbv`, and `.rbvs`, hover details for contracts, effects, counterexamples, proof scope, and expiry reasons, cross-buffer lookup including `.rbvs` contracts, and shutdown. Its versioned syntax quickfix removes one unmatched closing parenthesis only after rechecking the edited buffer. Older in-flight diagnostics are discarded after a newer document version arrives. CLI, LSP, and evidence replay share the isolated source-report check.

`rubyvow specs install|list|audit` manages local contract package manifests. Each package records the gem name/version and allowed range, real `.gem` digest, RBS/contract/effect payload digests, provenance, and verification scope. The store writes a local `manifest.lock` to detect changes to the installed manifest. This file is not an authenticated signature and does not authenticate provenance or the package source. Existing installed packages without a lock must be reinstalled from their original manifest and payloads into a fresh store. Install and audit report integrity as `TESTED`; they keep `trusted: false` and `approved: false` and do not grant approval or prove the package. Use `--store PATH` to select a local package directory. RV25/T37 integration is still incomplete; passing package checks do not establish a complete release gate.

Acceptance reports and evidence are generated locally under `artifacts/` by the commands above. Report writes use an exclusive lock and same-directory atomic rename. Reports include a fresh repository source inventory, its digest, the current plan digest, and a digest for each executed suite log. Replay verifies those values against the current checkout even when the report is incomplete; clean replay also reruns every landed suite. These generated files are ignored by Git because they contain machine-specific digests and run details. The latest local report is incomplete until unsupported gates are implemented.

The restricted RV19 transaction model API (`RubyVow::Core.check` with `transaction_model:` and `transaction_input:`) and its non-promoting evidence limits are documented in [docs/rv19-transactions.md](docs/rv19-transactions.md).
