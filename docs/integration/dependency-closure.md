# Independent replay and verified builds

`RubyVow::DependencyClosure.replay_candidate` independently checks a candidate report, the exact source manifest, the obligation dependency graph, proof artifact digests, and Lean replay. Ordinary Core reports can return `CANDIDATE_REPLAYED` with `candidate_only: true` and `promotion_eligible: false`; those SMT-backed candidate reports do not become release proofs. Candidate replay is useful for review and tamper detection and grants no release authority.

`DependencyClosure.check` adds the release gate. A report must use schema 3 and carry complete proof obligations plus an exact, independently replayed `full_k_proof`. The proof report is regenerated from the source in the trusted checkout; the report’s proof bytes, digests, source obligations, targets, and emitted Ruby bridge must match. The build manifest must use schema 1 and `artifact_kind: release_source`. The manifest and report must agree on targets, expected obligation keys, source paths and digests, generated artifact mappings, and axiom policy. Obligation IDs and dependency edges must be complete and acyclic; proof references and the reported goal digest must match the obligations; each Lean artifact is hashed and replayed again. The final gate also checks the exact checker file inventory recorded in `RubyVow::Core::CHECKER_FILES`.

## Producing a source proof report

Run `proof-report` on a RubyVow source file. This command generates a separate schema-3 report through the full-K proof producer; it does not change the status returned by `check` or `verify`.

```sh
bin/rubyvow proof-report examples/verified_withdraw.rbv --format json > work/verified-withdraw-proof.json
```

The current supported subset is a static class method declared `verified` or `total`, with `Integer` parameters and an `Integer` result, at least one `requires` clause and one `ensures` clause, and a single supported integer expression body. Contract expressions use the current integer/Boolean expression grammar. The proof producer binds each contract claim to the parsed source, exact K and IR terms, and the exact generated Ruby bytes; Lean checks the universal postcondition and the `fullK_accept_sound` theorem instance. Calls, collection methods, stateful bodies, loops, and unsupported types are outside this subset.

The certificate also requires a non-vacuity witness. It searches integer parameter tuples from -8 through 8; if it does not find a satisfying tuple in that range, it does not report `PROVED`, even when a witness might exist outside the search range. This search supplies only the required witness; the postcondition proof covers every admitted input.

A successful `proof-report` has `status: PROVED`, `complete: true`, and `promotion_eligible: false`. It contains the proof source, digests, target mapping, and emitted Ruby evidence needed for independent replay. It creates no approval, signing key, or release authority. Unsupported or invalid cases stay `NOT_PROVED`, `REJECTED`, or `UNKNOWN` and cannot pass `build --verified`.

The local Lean check timeout defaults to 90 seconds. Set `RUBYVOW_LEAN_TIMEOUT_SECONDS` to an integer from 90 through 600 to allow longer local checks; reports record the selected timeout and its source. Timeout and unavailable-tool results remain `UNKNOWN`.

The restricted `FullKProof` contract encoder currently includes ordered immutable records whose fields are `Integer` or `Bool`, including declared field reads in Boolean preconditions and postconditions. The record runtime is admitted only after the independent bridge verifies the ordered `Data.define` declaration in both source and emitted Ruby. Exception-only contracts require one unconditional direct `raise`, one matching declared `fails` outcome, and a corresponding `ensures_on`. Mixed normal/exception contracts are limited to a single top-level `if`/`else` with exactly one direct declared `raise` branch and one explicit integer `return` branch; both exits need a concrete witness satisfying the method preconditions. `elsif`, nested or sequential control flow, multiple exception classes, and implicit fallthrough are outside this encoder. These limits describe the contract encoder and do not narrow the intended RV23 K language; no whole-K/V42 completion claim follows from these cases.

## Build manifest for the example

The build manifest is a separate file. Its `source_manifest` must name the source file relative to the repository root, not an acceptance aggregate such as `artifacts/final.json`. For the example report above, the core shape is:

```json
{
  "schema": 1,
  "artifact_kind": "release_source",
  "synthetic_fixture": false,
  "targets": ["AccountMath.withdraw"],
  "source_manifest": [
    {"path": "examples/verified_withdraw.rbv", "digest": "<policy_digest from the proof report>"}
  ],
  "expected_keys": [
    "AccountMath.withdraw:ensures:1",
    "AccountMath.withdraw:ensures:2"
  ],
  "generated_artifacts": [
    {
      "target": "AccountMath.withdraw",
      "path": "generated/account-math-withdraw.rb",
      "digest": "<emitted_ruby_digest for this target in the proof report>"
    }
  ],
  "allowed_axiom_types": {
    "propext": "propext {a b : Prop} : (a ↔ b) → a = b",
    "Classical.choice": "Classical.choice.{u} {α : Sort u} : Nonempty α → α",
    "Quot.sound": "Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Quot.mk r a = Quot.mk r b"
  }
}
```

Use the exact `policy_digest` and target-specific `emitted_ruby_digest` from the report. The artifact path is a safe relative output path; it does not need to exist before staging. After a trusted manifest has been prepared, the build command is:

```sh
bin/rubyvow build --verified --evidence work/verified-withdraw-proof.json --manifest work/verified-withdraw-build.json --output work/staged-source --format json
```

The manifest is not an approval. It supplies the source and generated artifact bindings that the gate checks against the source proof report.

When an obligation names proof dependencies, the manifest must also include `dependency_axiom_permissions`, keyed by each consuming obligation id. Each value is the exact axiom-name-to-type map that consumer permits across its full transitive dependency closure. A dependency's own allowlist does not grant permission to its callers. Missing consumer policy returns `UNKNOWN`; a missing axiom or changed type returns `REJECTED`. With no dependency edges the field may be omitted. The protected release approval must include `dependency_axiom_permissions_digest`, the SHA-256 of compact canonical JSON containing both `allowed_axiom_types` and `dependency_axiom_permissions`. Release rechecks compare the approval binding with the exact manifest policy and replayed axiom audit. A missing digest returns `UNKNOWN`; a mismatch returns `REJECTED`.

The `check` command performs solver-free frontend, type annotation, effect-clause, supported-expression return-type, override, and Ruby syntax checks. It reports `CHECKED` with `proof_status: NOT_RUN`; use `verify` to run proof obligations. Bodies outside the supported static expression subset remain `UNKNOWN` in `check`.

Release approval is an external signed JSON document. It must bind `scope: release_source`, checker digest and manifest digest, environment digest (including resolved Lean and Z3 executable byte digests), targets, contract policy digest, goal digest, expected obligation keys, and every source path and digest. The detached Ed25519 signature covers compact UTF-8 JSON for the approval object with the `signature` field omitted and all object keys recursively sorted lexicographically; array order is preserved. The approval file and public key must resolve outside the source checkout. Their SHA-256 values must be pinned in the protected release job. The trusted checker digest must come from that same protected job. The candidate report cannot supply or override any of these values.

For a protected release job, provision these values from the independently controlled job configuration:

```text
RUBYVOW_TRUSTED_CHECKER_DIGEST
RUBYVOW_TRUSTED_CHECKER_APPROVAL_FILE
RUBYVOW_TRUSTED_CHECKER_APPROVAL_SHA256
RUBYVOW_TRUSTED_CHECKER_APPROVAL_PUBLIC_KEY_FILE
RUBYVOW_TRUSTED_CHECKER_APPROVAL_PUBLIC_KEY_SHA256
```

The source inventory is a second protected input. The trusted job must pin an inventory file and its complete `source_roots` list together; the candidate report's `input_manifest` is not used to discover candidate entries. The inventory file has schema 1 and exactly these fields: `schema`, `trusted_commit`, `source_roots`, `files`, and `inventory_sha256`. `source_roots` is a nonempty list of unique safe relative directory paths. `files` contains the size and SHA-256 record for every `.rbv` and `.rbvs` entry beneath those roots in the trusted checkout. The inventory digest is the canonical digest of `files`; the external file SHA-256 binds the roots and rows together. A new or removed `.rbv` or `.rbvs` entry, a changed protected contract, an omitted report input, or a narrowed root list cannot be approved by the candidate report.

The external job supplies these inventory pins:

```text
RUBYVOW_TRUSTED_SOURCE_BASELINE_ROOT
RUBYVOW_TRUSTED_SOURCE_BASELINE_COMMIT
RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_FILE
RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_FILE_SHA256
RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_SHA256
RUBYVOW_TRUSTED_SOURCE_BASELINE_DIGEST
```

The trusted checkout and inventory file must be outside the candidate checkout. The release gate enumerates candidate entries under the pinned roots, checks the actual candidate Git commit, compares `.rbv` target signatures and contracts against the trusted inventory, and binds the resulting baseline digest into the signed checker approval. `.rbvs` sidecars are included in the entry and target inventories; their bytes must match the protected baseline exactly, and their declared targets must appear in the report target and input manifest. The gate repeats this check after Full-K replay before returning `VALID`. A missing pin returns `UNKNOWN`; a stale, narrowed, or changed inventory returns `REJECTED`. The test-only controls use separate temporary Git checkouts and ephemeral test keys; they do not provision production pins.

The approval signer and protected job owner must be independent of the candidate source being evaluated. Do not derive the approval, trusted digest, key, or their pins from candidate-controlled files or ordinary build arguments. This repository does not provision a release signing key, approval, or protected CI settings. With any required provenance missing, `check` returns `UNKNOWN` and `promotion_eligible: false`; malformed or mismatched bindings return `REJECTED`. The test suite uses a temporary test-only key to exercise signature verification and mismatch rejection. That key is generated in the test process and cannot authorize a release.

`rubyvow build --verified` calls the release gate before creating a staging directory. `UNKNOWN` or `REJECTED` produces no published output and no stage directory. A `VALID` result is required before source files can be copied into a staging directory and atomically renamed to the requested output. No genuine protected approval is provisioned in this checkout, so verified build promotion remains guarded.
