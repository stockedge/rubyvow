# Soundness and checker mutation controls

The T54 fixed mutation inventory is defined in `lib/rubyvow/soundness/mutation_corpus.rb`. The tests run controlled fixtures under `test/soundness/fixtures/` and use public checker, evidence, solver, consumer, and dependency-closure boundaries. They do not edit the live checker or global solver settings. A mutation is counted only when its probe fires and the test observes the expected rejection or non-success result.

| ID | Injected fault | Observed control |
| --- | --- | --- |
| F01 | `withdraw` adds instead of subtracting | CRuby computes 130 for 100/30; Core reports `REFUTED` for the fixed contract |
| F02 | Producer exit inventory loses an early return or exception exit | Independent Prism inventory reports the missing return or raise key |
| F03 | Duplicate, missing, zero, or unregistered obligations/targets | Independent source checker reports duplicate, coverage, and target-set mismatches |
| F04 | Contract result is ignored; theorem is replaced by `True` or an existential claim | Independent source checking rejects changed claims and theorem/contract binding |
| F05 | Boolean translation is changed; nil and false are conflated; big integer is narrowed | K correspondence produces concrete source/IR differences; an executed fixed-width Ruby mutant differs at `2^100` |
| F06 | Dependency assumptions are cyclic or contradictory; all paths have no normal exit | Dependency closure reports a cycle, rejects external assumptions, Core reports `NO_NORMAL_EXIT`, and CLI rejects empty obligations |
| F07 | Solver returns false UNSAT, empty stdout, or timeout | Concrete contradiction reports `UNKNOWN` with `SMT_DOMAIN_CONTRADICTS_WITNESS`; malformed output and timeout remain `UNKNOWN` |
| F08 | Unapproved axiom, native evaluation axiom, foreign same-name axiom, or changed proof artifact | Lean/audit controls reject the axiom paths and the tampered artifact digest |
| F09 | Stale checker digest, duplicate obligations/keys, duplicate JSON keys, or truncated output | Evidence checker and JSON parser reject stale or malformed inputs |
| F10 | Source or dependency artifact changes after hashing; evidence from another source is mixed in; two controlled builds race | Source digest validation and build-manifest comparison reject changed inputs; the isolated staging fixture permits one winner, then rejects a post-gate source change before rename |
| F11 | `CONDITIONAL`, `STALE`, `UNKNOWN`, or `SMT_VALID` is presented to consumers; CI skips a case | CLI adjudication stays nonzero; in-process LSP shows `STALE` as a warning; acceptance rejects skipped cases |
| F12 | Checker is always true or always false | Positive identity/withdraw/TenantIsolation controls and a refuted withdraw mutant are checked together |

Run the fixed corpus with explicit local tools:

```powershell
$env:RUBYVOW_Z3 = 'C:\path\to\z3.exe'
$env:RUBYVOW_LEAN = 'C:\path\to\lean.exe'
& 'C:\path\to\ruby.exe' -Ilib test/soundness/mutation_corpus_test.rb
```

The corpus summary intentionally reports `protected_replay_complete: false`. F01 and F05 are categorized as target-code mutations; F02-F04 and F06-F12 are categorized as checker mutations. Both groups must independently match their fixed inventory (2 and 10 cases), and signed receipt validation recomputes the groups from case records. The trusted job executes the fixed corpus from the trusted checkout and reads candidate checkout files as data; it does not run candidate Ruby or Lean source. It also replays the checked-in general K theorem. This does not prove Ruby-to-K translation for every generated artifact. The `2^100` fixed-width probe executes a mutated Ruby function and does not establish correspondence for every generated translation. F10's one-winner race and post-gate mutation are controlled staging fixtures whose dependency gate is stubbed; they are not a production approval race. F11 exercises the LSP server and acceptance summarizer in process. T54's scratch recovery mutates a copied source, observes stale dependent ledger entries, restores the source, regenerates and replays the report, refreshes dependent evidence hashes, and confirms the approval gate remains closed. It does not modify the live plan. T54 remains guarded until external repository protection, required-check configuration, independent review, and remaining full-system concurrency and generated-translation evidence are in place.

`tools/verify_t54_receipt.rb` verifies a detached Ed25519 T54 receipt against protected external pins. The trusted job emits an unsigned payload only after T48, T54, F01-F12, and the candidate replay all pass. The payload binds both commits, complete tracked inventories, toolchain digests, named test executions, structured mutation reasons and controls, theorem replay, recovery, and candidate replay. Verification uses only a public key and protected digest/commit pins; the repository does not create or configure the signing key. A valid receipt means those exact finite checks ran in the signed environment. It does not change acceptance's incomplete T54 status, establish production release approval, or set `release_promotion` true.

Every local acceptance JSON report includes `final_report_assurance`, which lists excluded proof claims, explicit trusted assumptions, upstream asset adoption decisions, and remaining risks. Each item points to repository evidence files by path, and `evidence_refs` records the current SHA-256 of those files. `bin/replay-evidence` recomputes the catalogue and digests before returning even an incomplete report; editing the summary and refreshing its outer digest does not make it valid. The summary never upgrades suite states or enables release promotion. It records that source-to-K correspondence, arbitrary Ruby runtime behavior, and specification-wide soundness remain outside the proved scope.
