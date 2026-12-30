# Unprivileged independent-checker job

`.github/workflows/trusted-checker-t48-t54.yml` checks out the pull request base at its recorded commit into `trusted/` and the requested head commit into `candidate/`. It runs `trusted/tools/trusted_checker_job.rb` and T48/T54, the F01-F12 corpus, and the receipt-verifier tests only from the trusted checkout. The entrypoint verifies both checked-out commit IDs, accepts only the exact `GITHUB_WORKSPACE/candidate` directory, rejects symlinks and non-regular files, and places limits on candidate inventory size. It never loads, requires, sources, or runs candidate code. It hashes candidate files as data. Optional candidate evidence and manifest files are bounded JSON inputs; the release gate is called with every trusted approval value explicitly set to `nil`, and any `VALID` response is treated as a job error.

The workflow requests only `contents: read`, uses `pull_request`, disables checkout credential persistence and submodules, and has no secrets, write token permissions, `pull_request_target`, manual trigger, artifact upload, approval mutation, or release step. It pins checkout, Ruby setup, and Lean action revisions. It runs trusted T48, T54, the receipt-verifier tests, and F01-F12 rejection/mutation controls with Ruby 3.4.13, Prism 2.1.0, Z3, and the trusted checkout's Lean toolchain file. The T54 corpus receipt includes one record per mutation, matched expected reason tokens, a typed general-theorem replay receipt, and an evidence digest. Submitted candidate report/manifest data to the release-gate diagnostic path yields a nonzero `UNKNOWN` or `REJECTED` job result; candidate-source replay has a separate non-promoting result.

The workflow also passes the candidate `examples/verified_withdraw.rbv` path as data to `--replay-source`. The trusted checkout binds that source's hash to the pre-replay candidate inventory, parses the `.rbv` file, and regenerates Lean proof source with its own checker; it never executes candidate Ruby or candidate-supplied Lean. Its schema-3 receipt records the IR proof replay and the separate translation-certificate replay status. If translation replay is incomplete, the receipt is `CONDITIONAL`, `complete: false`, and includes `TRANSLATION_REPLAY_INCOMPLETE`; the job exits nonzero. It always has `promotion_eligible: false` and `release_promotion: false`; it covers one candidate example and does not establish target completeness or external approval. The existing `--evidence/--manifest` path still rejects inline candidate Lean source and remains a release-gate diagnostic path.

For a local smoke run, prepare separate trusted and candidate checkouts and set these variables to their actual commit IDs and workspace:

```powershell
$env:GITHUB_WORKSPACE = 'C:\path\to\job-workspace'
$env:RUBYVOW_TRUSTED_COMMIT = '<base commit id>'
$env:RUBYVOW_CANDIDATE_COMMIT = '<candidate commit id>'
$env:RUBYVOW_LEAN = 'C:\path\to\lean.exe'
$env:RUBYVOW_Z3 = 'C:\path\to\z3.exe'
& 'C:\path\to\ruby.exe' trusted\tools\trusted_checker_job.rb `
  --candidate-root "$env:GITHUB_WORKSPACE\candidate" --suite t48,t54
```

This is an unprivileged CI scaffold, not a release approval authority. A pull request can modify its workflow unless repository rules protect the workflow path. Repository administrators must protect the base workflow and entrypoint, require this check, restrict changes to trusted checker files and pinned actions, and control the base branch. Those settings cannot be applied from this checkout. The job has no protected release key or approval and does not set `RUBYVOW_TRUSTED_*`; promotion remains unavailable. Passing T48/T54 means the trusted finite controls ran, not that the candidate was proof-replayed or that the full soundness theorem was independently established.

## T54 signed replay receipt

When all four trusted suites pass and the candidate source replay is complete, the JSON output includes `t54_protected_receipt_payload`. This is an unsigned payload for a separate protected attestation service. It binds both checkout commits, complete tracked trusted and candidate inventories, Ruby/Lean/Z3 executable digests and versions, Prism version, the actual per-test run names and counts, every structured F01-F12 observation, the general theorem replay receipt, and the complete candidate replay receipt. It does not contain a signature and cannot itself establish protected replay.

The independent verifier accepts only a detached Ed25519 signature over canonical JSON for that payload. The signed envelope is `{ "schema": 1, "payload": <payload>, "signature": <canonical Base64> }`. The caller supplies the expected receipt and public-key byte digests, trusted and candidate commit IDs, both inventory digests, and expected toolchain digest through protected `RUBYVOW_T54_*` environment values:

- `RUBYVOW_T54_RECEIPT_SHA256`
- `RUBYVOW_T54_PUBLIC_KEY_FILE` and `RUBYVOW_T54_PUBLIC_KEY_SHA256`
- `RUBYVOW_T54_TRUSTED_COMMIT` and `RUBYVOW_T54_SOURCE_INVENTORY_SHA256`
- `RUBYVOW_T54_CANDIDATE_COMMIT` and `RUBYVOW_T54_CANDIDATE_INVENTORY_SHA256`
- `RUBYVOW_T54_TOOLCHAIN_SHA256`

The command has no flags that can override these pins. The public key must resolve outside the checkout:

```powershell
& $ruby tools/verify_t54_receipt.rb --receipt $receiptPath
```

The verifier checks the signature, pins, full inventory digests, all three suite results, exact corpus reason/status/control evidence, theorem replay fields, required recovery checks, and candidate replay binding. Any missing pin, altered receipt, different commit, inventory, toolchain, or incomplete candidate replay fails closed. Its successful result is scoped to the T54 receipt and always has `release_promotion: false`. No signing key, attestation service, protected pins, or repository settings are provisioned here; acceptance remains incomplete until those external controls exist.

`bin/acceptance --suite t48` and `--suite t54` require the protected T54 receipt and its external pins (`RUBYVOW_T54_RECEIPT_FILE`, public key file, receipt/key digests, trusted/candidate commits, both inventory digests, and toolchain digest). The receipt and public key must be regular files outside the checkout. Acceptance recomputes the current candidate inventory, verifies the detached signature and all protected bindings, checks the selected T48 or T54 named test record, then reruns that suite locally. A valid receipt is evidence for the signed protected run; a local rerun is reported separately and does not set release promotion.

T40 uses a distinct detached Ed25519 receipt because its installed-gem scenarios are not part of the T54 payload. Its envelope payload must use schema 1 and kind `rubyvow.t40.protected-installed-gem`, bind externally pinned trusted/candidate commits plus source, candidate, and toolchain digests, and include exact successful run records for `end_to_end_test.rb`, `t40_repaired_policy_proof_test.rb`, and `t40_second_environment_test.rb`. It records `A_permission`, `B_orders`, `B_concurrency`, `C_install_remove`, and `D_tasks_replay` as passed with evidence digests and `release_promotion: false`. Configure `RUBYVOW_T40_RECEIPT_FILE`, `RUBYVOW_T40_PUBLIC_KEY_FILE`, `RUBYVOW_T40_RECEIPT_SHA256`, `RUBYVOW_T40_PUBLIC_KEY_SHA256`, and the five `RUBYVOW_T40_*` commit/inventory/toolchain pins only in protected job configuration. The repository does not mint or sign this receipt. The current unsigned `rubyvow_t40_candidate_evidence` object is incomplete and cannot enable T40 acceptance.
