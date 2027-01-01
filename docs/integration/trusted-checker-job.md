# Unprivileged independent-checker job

`.github/workflows/trusted-checker-t48-t54.yml` checks out the pull request base at its recorded commit into `trusted/` and the requested head commit into `candidate/`. It runs `trusted/tools/trusted_checker_job.rb` and T48/T54, the F01-F12 corpus, and the receipt-verifier tests only from the trusted checkout. The entrypoint verifies both checked-out commit IDs, accepts only the exact `GITHUB_WORKSPACE/candidate` directory, rejects symlinks and non-regular files, and places limits on candidate inventory size. It never loads, requires, sources, or runs candidate code. It hashes candidate files as data. Optional candidate evidence and manifest files are bounded JSON inputs; the release gate is called with every trusted approval value explicitly set to `nil`, and any `VALID` response is treated as a job error.

The workflow requests only `contents: read`, uses `pull_request`, disables checkout credential persistence and submodules, and has no secrets, write token permissions, `pull_request_target`, manual trigger, artifact upload, approval mutation, or release step. It pins checkout, Ruby setup, and Lean action revisions. It runs trusted T48, T54, the receipt-verifier tests, and F01-F12 rejection/mutation controls with Ruby 3.4.13, Prism 2.1.0, Z3, and the trusted checkout's Lean toolchain file. The T54 corpus receipt includes one record per mutation, matched expected reason tokens, a typed general-theorem replay receipt, and an evidence digest. Submitted candidate report/manifest data to the release-gate diagnostic path yields a nonzero `UNKNOWN` or `REJECTED` job result; candidate-source replay has a separate non-promoting result.

The workflow passes the candidate `examples/verified_withdraw.rbv` path as data to `--replay-source` as a trigger. The trusted checkout independently enumerates every target-bearing candidate `.rbv` source, binds each hash to the candidate inventory, and regenerates and replays each source with its own checker; the requested path must be in that set. It never executes candidate Ruby or candidate-supplied Lean. The schema-3 receipt lists every required source and its targets. Missing or unproved source evidence produces `UNKNOWN` with `ALL_TARGET_REPLAY_INCOMPLETE`; incomplete translation replay produces `CONDITIONAL` with `TRANSLATION_REPLAY_INCOMPLETE`; either result exits nonzero. It always has `promotion_eligible: false` and `release_promotion: false` and does not establish external approval. The existing `--evidence/--manifest` path still rejects inline candidate Lean source and remains a release-gate diagnostic path.

## RV38 protected source scope and multiline headers

The trusted [`ProtectedSourceBaseline`](../../lib/rubyvow/soundness/protected_source_baseline.rb)
derives its expected target scope from the pinned trusted checkout, then reads
candidate source bytes as inventory-bound data. It compares target identity,
verified/total mode, the complete method header, clause records, and selected
call/exit records with their branch paths. A candidate path may split a trusted
path across a condition only when both `true` and `false` branches cover the
same call or exit record. One-sided moves, missing records, added records, and
duplicate-count loss are rejected. Expression-only implementation edits are
not compared byte-for-byte here; they still pass only if the trusted
FullK/Prism replay independently checks the current source and its contract.

The `.rbv` frontend and independent Prism inventory support typed parameter
lists spanning lines, with the return annotation on the closing-parameter
line. The protected baseline binds the header through that line, and frontend
results retain the header and parameter source locations. Missing closing
parentheses or malformed return headers produce a source diagnostic; they do
not silently disappear from the parser's method list. The proof producer also
compares its frontend-derived method against a raw Prism inventory of receiver,
parameters, return type, clauses, and body. See the focused
[`FullK multiline tests`](../../test/named/full_k_proof_test.rb) and
[`protected baseline tests`](../../test/ci/trusted_candidate_replay_test.rb).

These source checks remain restricted to the supported RubyVow method and
control-flow subset. They do not enumerate every Ruby construct or prove the
truth of the trusted baseline's business intent. The workflow remains
candidate-only and non-promoting; this description is not a claim that the
full RV38 acceptance gate or external approval has completed.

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

`tools/t40_protected_job.rb` verifies the candidate `.gem` archive file by file against the pinned candidate checkout before installation. It rejects extensions, unsafe paths, non-regular archive entries, unexpected members, untracked source substitutions, and source/payload digest mismatches. It then asks a separately provisioned unprivileged sandbox runner to execute the trusted T40 suites against that exact package. The sandbox runner is pinned by `RUBYVOW_T40_SANDBOX_RUNNER_SHA256`; its protocol requires a distinct unprivileged identity, no network, no secrets, read-only checkouts/package, and a fresh working directory. The harness receives no signing or approval material.

Invocation inside the protected orchestration:

```sh
RUBYVOW_T40_TRUSTED_COMMIT="$TRUSTED_COMMIT" \
RUBYVOW_T40_CANDIDATE_COMMIT="$CANDIDATE_COMMIT" \
RUBYVOW_T40_SOURCE_INVENTORY_SHA256="$SOURCE_INVENTORY_SHA256" \
RUBYVOW_T40_CANDIDATE_INVENTORY_SHA256="$CANDIDATE_INVENTORY_SHA256" \
RUBYVOW_T40_TOOLCHAIN_SHA256="$TOOLCHAIN_SHA256" \
RUBYVOW_T40_SANDBOX_RUNNER="$TRUSTED_SANDBOX_RUNNER" \
RUBYVOW_T40_SANDBOX_RUNNER_SHA256="$SANDBOX_RUNNER_SHA256" \
RUBYVOW_T40_BWRAP="/usr/bin/bwrap" \
RUBYVOW_T40_BWRAP_SHA256="$BWRAP_SHA256" \
RUBYVOW_T40_POSTGRES_BIN_DIR="$POSTGRES_BIN_DIR" \
RUBYVOW_T40_INITDB_SHA256="$INITDB_SHA256" \
RUBYVOW_T40_PG_CTL_SHA256="$PG_CTL_SHA256" \
RUBYVOW_T40_POSTGRES_SHA256="$POSTGRES_SHA256" \
RUBYVOW_T40_CANDIDATE_GEM_SHA256="$CANDIDATE_GEM_SHA256" \
RUBYVOW_T40_BUILD_APPROVAL_FILE="$PUBLIC_APPROVAL_FILE" \
RUBYVOW_T40_BUILD_APPROVAL_SHA256="$PUBLIC_APPROVAL_SHA256" \
RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE="$APPROVAL_PUBLIC_KEY_FILE" \
RUBYVOW_T40_BUILD_PUBLIC_KEY_SHA256="$APPROVAL_PUBLIC_KEY_SHA256" \
RUBYVOW_T40_TRUSTED_CHECKER_DIGEST="$TRUSTED_CHECKER_DIGEST" \
ruby tools/t40_protected_job.rb \
  --candidate-root "$GITHUB_WORKSPACE/candidate" \
  --candidate-gem artifacts/rubyvow.gem \
  --output "$RUNNER_TEMP/t40-payload-candidate.json"
```

The sandbox runner accepts one JSON request on stdin with protocol `rubyvow.t40.unprivileged.v1` and returns exactly `exit_code`, `stdout`, `stderr`, `evidence_json`, `unprivileged_identity`, `network_disabled`, `secrets_unavailable`, `inputs_read_only`, `postgresql_started`, `postgresql_isolated`, and `postgresql_stopped`. The end-to-end T40 suite launches the RV22 check as a child, so that outer suite receives a fresh PostgreSQL data directory and private Unix socket inside sandbox tmpfs. The runner injects a temporary local `RUBYVOW_PG_URL`, disables external networking, and stops the service before returning. No external database credentials are passed. The tool parses actual test summaries and exact method names. Candidate-generated evidence files and status claims are not inputs to payload construction. The pinned sandbox runner digest is part of the T40 toolchain digest, so `RUBYVOW_T40_TOOLCHAIN_SHA256` must cover the same runner binary used for the suite.

For verified build coverage, protected orchestration supplies a detached external approval file and its pinned public key. The trusted harness checks their file digests and Ed25519 key type, then the trusted `DependencyClosure.external_checker_approval` verifier checks the signature and report, checker, environment, policy, target, and source bindings before the installed gem receives only those public files and pins. A test-only approval is rejected. The private signing key is never passed to the T40 process.

The ordinary local test path retains its ephemeral approval control for nonpromoting development tests. Protected mode takes a separate branch and requires the externally pinned approval verified above; it does not use or accept the ephemeral key. T40 D also requires real cancellation/join/resource-release evidence and a successful verified build tied to that external approval digest. A protected approval, sandbox runner, and its local service provisioning must be configured by the external job. The tool creates no signature, does not grant approval, and cannot complete T40 while those prerequisites are absent.

The Linux endpoint is [t40_linux_sandbox_runner.rb](../../tools/t40_linux_sandbox_runner.rb). Provision a separate trusted copy outside both checkouts and pin its bytes. It requires Bubblewrap user namespaces; it does not create system users, change permissions, install packages, or modify GitHub configuration. It fails closed if the pinned Bubblewrap or PostgreSQL binaries differ, if user/network namespaces are unavailable, or if the runtime is outside the system runtime tree. Bubblewrap clears the inherited environment, snapshots and rehashes the candidate gem and public approval inputs, mounts `/usr` and a small read-only set of system configuration paths, then mounts the trusted/candidate checkouts read-only. The request inside the sandbox uses `/trusted` and `/candidate` aliases and contains no host checkout or approval paths. Git metadata is masked, and ignored `work` and `artifacts` outputs are hidden behind fresh sandbox mounts. Sandbox tmpfs areas have fixed size ceilings. It does not mount host home directories or writable host output directories. The candidate runs as UID/GID 65534 inside user, PID, IPC, UTS, and network namespaces. RV22 gets a fresh PostgreSQL data directory in sandbox tmpfs, a private Unix socket, no host or external network, and no supplied database credentials; the runner confirms shutdown before returning.

The sandbox protocol passes the exact Bubblewrap and `initdb`, `pg_ctl`, and `postgres` paths and hashes. Those binaries, the sandbox runner, Ruby/Lean/Z3/Prism, and their versions are bound by the T40 toolchain pin. The runner response is bounded and parsed by the trusted outer tool; `evidence_json` comes from the trusted end-to-end suite after it ran with the candidate package installed. On non-Linux hosts this endpoint cannot execute and the outer tool rejects the job without launching candidate code.
