# Soundness and checker mutation controls

The T54 fixed mutation inventory is defined in `lib/rubyvow/soundness/mutation_corpus.rb`. The tests run controlled fixtures under `test/soundness/fixtures/` and use public checker, evidence, solver, consumer, and dependency-closure boundaries. They do not edit the live checker or global solver settings. A mutation is counted only when its probe fires and the test observes the expected rejection or non-success result.

| ID | Injected fault | Observed control |
| --- | --- | --- |
| F01 | `withdraw` adds instead of subtracting | CRuby computes 130 for 100/30; Core reports `REFUTED` for the fixed contract |
| F02 | Producer exit inventory loses an early return | Independent Prism inventory reports `EXIT_INVENTORY_MISMATCH` and the missing return key |
| F03 | Duplicate, missing, or unregistered obligations/targets | Independent source checker reports duplicate, coverage, and target-set mismatches |
| F04 | Contract or same-named theorem is changed | Independent source checking rejects claim mismatch and a replacement theorem claiming `True` |
| F05 | Boolean translation is changed; nil and false are conflated; big integer is truncated | K correspondence produces concrete source/IR differences; `2^100 + 1` differs from a 64-bit truncation control |
| F06 | Dependency assumptions are cyclic or contradictory; no obligation provides an entry witness | Dependency closure reports a cycle, rejects external assumptions, and CLI does not accept empty obligations |
| F07 | Solver returns false UNSAT, empty stdout, or timeout | Concrete contradiction reports `UNKNOWN` with `SMT_DOMAIN_CONTRADICTS_WITNESS`; malformed output and timeout remain `UNKNOWN` |
| F08 | Unapproved axiom, native evaluation axiom, foreign same-name axiom, or changed proof artifact | Lean/audit controls reject the axiom paths and the tampered artifact digest |
| F09 | Stale checker digest, duplicate obligations/keys, duplicate JSON keys, or truncated output | Evidence checker and JSON parser reject stale or malformed inputs |
| F10 | Source changes after hashing or evidence from another source is mixed in | Source digest validation and build-manifest comparison reject promotion inputs |
| F11 | `CONDITIONAL`, `STALE`, `UNKNOWN`, or `SMT_VALID` is presented to consumers | CLI adjudication remains nonzero; shared consumer diagnostics remain warnings |
| F12 | Checker is always true or always false | Positive identity/withdraw/TenantIsolation controls and a refuted withdraw mutant are checked together |

Run the fixed corpus with explicit local tools:

```powershell
$env:RUBYVOW_Z3 = 'C:\path\to\z3.exe'
$env:RUBYVOW_LEAN = 'C:\path\to\lean.exe'
& 'C:\path\to\ruby.exe' -Ilib test/soundness/mutation_corpus_test.rb
```

The corpus summary intentionally reports `protected_replay_complete: false` and `general_soundness_theorem_replayed: false`. These tests are finite fault-injection controls, not a replay of the protected K soundness theorem. F05's fixed-width case and F06's divergence case have finite controls but are not yet independently proved across the full source semantics. F10 does not yet exercise a live dependency-gem replacement or concurrent promotion race; F11 does not yet run the real LSP and CI consumer processes. T54 remains guarded until those end-to-end controls and a genuine independent protected replay are available.
