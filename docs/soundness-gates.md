# Soundness gate status

The fixed fault corpus below follows the agent specification's F01–F12 list. Existing unit tests cover selected checker and CLI boundaries. This matrix is a gap record, not evidence that T54 passed; `t54` remains unsupported until every required mutation is reached, rejected for the specified reason, and replayed in the protected checker job.

| Fault | Current local coverage | Remaining gap |
|---|---|---|
| F01 withdraw implementation mutation | T03 executes the subtraction-to-addition mutant through the core and real CRuby; the observed witness result is compared with both arithmetic outcomes | Fixed corpus breadth and protected replay remain incomplete |
| F02 tenant authorization and deleted exits | Partial T54 mutates the tenant policy so a cross-tenant admin is accepted by real CRuby, derives producer exits from the mutated AST, then rejects that producer inventory against the independent original Prism exit key | Exception-exit mutation and the full protected corpus are not present |
| F03 duplicate, missing, zero, and new targets | T02 and T50 check malformed inputs, target changes, and equal-count obligation substitution | No protected checker job observes all mutations against fixed AST-derived target inventory |
| F04 theorem/quantifier/contract substitution | T19 and T50 reject wrong propositions and swapped claims | Full quantifier, dependency-definition, and ignored-result mutation corpus is absent |
| F05 short circuit, nil/false, fixed-width arithmetic | T03 exercises arbitrary precision; T22 covers selected typed patterns | No complete differential corpus for short circuit, nil/false, and width truncation |
| F06 contradictory assumptions, cycles, divergence | T21 rejects invalid contract dependency closures; T52 rejects contradictory preconditions | No recursive assumption-cycle and all-path divergence proof corpus |
| F07 false UNSAT, empty output, timeout | T51 checks false UNSAT against a replayed counterexample, empty output, timeout, and persistent solver quarantine | Quarantine persistence is local to the configured checkout; the protected independent job is not configured |
| F08 sorry, unapproved, native, and changed-name axioms | T19 and T52 reject indirect axioms, sorry, `native_decide`, and a foreign namespaced `propext` | Full dependency provenance across imported compiled environments is not verified |
| F09 stale JSON, unknown states, duplicate keys, truncation | T20 checks invalid JSON, duplicate JSON object keys, duplicate/missing suite rows, and unknown status strings | Stale success is not exercised through every consumer; interrupted source/report pairs are not tested across the full publication boundary |
| F10 post-check source/dependency mutation and mixed runs | T18 checks source, environment, and checker invalidation; T20 checks repository and log digests | No protected promotion step rechecks exact bytes and approval immediately before verified-build publication |
| F11 CLI/LSP/CI status divergence | CLI and LSP use the shared isolated source-report check and status diagnostics; evidence replay uses the same consumer check. Tests cover shared exit mapping, UTF-16 diagnostic positions, external `.rbvs` lookup, and discarding old in-flight results | Code actions open review evidence rather than generate an edit; the full editor/protected-job suite is incomplete, so T38 stays unsupported |
| F12 always-true/always-false checker mutants | T54 runs positive and negative controls against the real adjudicator and verifies always-zero and always-one decision mutants fail one side | Mutations are isolated decision lambdas, not a rebuilt protected checker binary; the full fault corpus is absent |

## RV41 consistency

Final proof replay requires the schema 3 run ID, policy/input manifest, expected and checked keys, independently recomputed goal digest, environment and checker digests, artifact-linked proof references, replay result, TCB, reason codes, and obligation metadata. It compares these fields with a fresh isolated checker process. The current Core report does not produce a final `PROVED` envelope, so this gate intentionally rejects it.

Acceptance reports are written with an exclusive lock and same-directory rename. This protects the acceptance snapshot from partial writes and concurrent writers. The `build --verified` command remains unsupported, so no verified artifact is published by this implementation.
