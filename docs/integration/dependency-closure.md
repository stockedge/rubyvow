# Independent replay and verified builds

`RubyVow::DependencyClosure.replay_candidate` independently checks the source report, the exact source manifest, the obligation dependency graph, proof artifact digests, and Lean replay. Its result is `CANDIDATE_REPLAYED` with `candidate_only: true` and `promotion_eligible: false`. Candidate replay is useful for review and tamper detection; it grants no release authority.

`DependencyClosure.check` adds the release gate. A report must use schema 3 and claim a complete `PROVED` result from an independent checker. The build manifest must use schema 1 and `artifact_kind: release_source`. The manifest and report must agree on targets, expected obligation keys, source paths and digests, and axiom policy. Obligation IDs and dependency edges must be complete and acyclic; proof references and the reported goal digest must match the obligations; each Lean artifact is hashed and replayed again. The final gate also checks the exact checker file inventory recorded in `RubyVow::Core::CHECKER_FILES`.

Release approval is an external signed JSON document. It must bind `scope: release_source`, checker digest and manifest digest, environment digest (including resolved Lean and Z3 executable byte digests), targets, contract policy digest, goal digest, expected obligation keys, and every source path and digest. The detached Ed25519 signature covers compact UTF-8 JSON for the approval object with the `signature` field omitted and all object keys recursively sorted lexicographically; array order is preserved. The approval file and public key must resolve outside the source checkout. Their SHA-256 values must be pinned in the protected release job. The trusted checker digest must come from that same protected job. The candidate report cannot supply or override any of these values.

For a protected release job, provision these values from the independently controlled job configuration:

```text
RUBYVOW_TRUSTED_CHECKER_DIGEST
RUBYVOW_TRUSTED_CHECKER_APPROVAL_FILE
RUBYVOW_TRUSTED_CHECKER_APPROVAL_SHA256
RUBYVOW_TRUSTED_CHECKER_APPROVAL_PUBLIC_KEY_FILE
RUBYVOW_TRUSTED_CHECKER_APPROVAL_PUBLIC_KEY_SHA256
```

The approval signer and protected job owner must be independent of the candidate source being evaluated. Do not derive the approval, trusted digest, key, or their pins from candidate-controlled files or ordinary build arguments. This repository does not provision a release signing key, approval, or protected CI settings. With any required provenance missing, `check` returns `UNKNOWN` and `promotion_eligible: false`; malformed or mismatched bindings return `REJECTED`. The test suite uses a temporary test-only key to exercise signature verification and mismatch rejection. That key is generated in the test process and cannot authorize a release.

`rubyvow build --verified` calls the release gate before creating a staging directory. `UNKNOWN` or `REJECTED` produces no published output and no stage directory. A `VALID` result is required before source files can be copied into a staging directory and atomically renamed to the requested output. No genuine protected approval is provisioned in this checkout, so verified build promotion remains guarded.
