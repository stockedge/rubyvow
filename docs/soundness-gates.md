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
| F10 | Source or dependency artifact changes after hashing; evidence from another source is mixed in | Source digest validation and build-manifest comparison reject changed inputs; verified build does not stage incomplete evidence |
| F11 | `CONDITIONAL`, `STALE`, `UNKNOWN`, or `SMT_VALID` is presented to consumers; CI skips a case | CLI adjudication stays nonzero; in-process LSP shows `STALE` as a warning; acceptance rejects skipped cases |
| F12 | Checker is always true or always false | Positive identity/withdraw/TenantIsolation controls and a refuted withdraw mutant are checked together |

Run the fixed corpus with explicit local tools:

```powershell
$env:RUBYVOW_Z3 = 'C:\path\to\z3.exe'
$env:RUBYVOW_LEAN = 'C:\path\to\lean.exe'
& 'C:\path\to\ruby.exe' -Ilib test/soundness/mutation_corpus_test.rb
```

The corpus summary intentionally reports `protected_replay_complete: false` and `general_soundness_theorem_replayed: false`. These are finite fault-injection controls, not a replay of the protected K soundness theorem. The `2^100` fixed-width probe executes a mutated Ruby function, but it does not establish correspondence for every generated translation. F10 checks changed dependency bytes and mixed source manifests, but does not create a real concurrent promotion race. F11 exercises the LSP server and acceptance summarizer in process. A scratch-only invalidation/recovery test uses `RubyVow::Ledger.refresh_stale!` to stale dependent evidence after mutation, then restore it after fresh hashes are supplied; it does not touch the live plan. T54 remains guarded until the independent protected replay and remaining full-system concurrency and generated-translation evidence are available.
