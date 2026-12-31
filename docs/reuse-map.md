# RubyLemma reuse map

This map records which RubyLemma components RubyVow actually calls and which were inspected only as references. It is pinned to the read-only checkout `work/review-rubylemma` at revision `415f583d81b16fcb8185e1ba1e2969c956b95342`. The checkout was clean during the V00 comparison. RubyVow verifies this revision when constructing its adapter and does not modify upstream files.

## Reused through a versioned CLI boundary

| Upstream source | RubyVow input and output | Decision and evidence | Limits |
|---|---|---|---|
| `tools/version_space_cegis.rb`; `lib/rails_formal/version_space_cegis.rb` | `lib/rubyvow/adapters/rubylemma.rb` invokes the CLI with explicit `--spec`, `--impl-file`, `--class`, `--method`, `--max-rounds`, and `--allow-execution` arguments in an argv array. Upstream emits JSON on stdout and an exit status. The adapter returns parsed report, stdout, stderr, exit status, and pinned revision. | Adopted for fixture-backed candidate discrimination. `test/conformance/T15_test.rb` checks two distinct candidate results, a raising implementation, missing Z3, pinned SHA, and clean checkout. `test/base_suites/package_test.rb` checks the adapter from an installed gem. | `converged` means convergence within the upstream fixture, grammar, and solver. It is not a proof, approval, or general Rails guarantee. Execution and Z3 are required. Timeout, malformed output, and tool failures remain non-success states. |

## Inspected as references, not integrated implementation

| Upstream source | Observed interface or behavior | RubyVow treatment and rationale |
|---|---|---|
| `tools/recover_app_rules.rb`; `lib/rails_formal/app_rule_recovery.rb` | CLI accepts `--allow-execution --root APP` and reports candidate rules. | Reference only. No RubyVow caller imports the module or invokes the CLI. Recovered rules remain candidates from application execution. |
| `lib/rails_formal/domain_synthesis.rb`; `lib/rails_formal/rails_witness_adapter.rb` | Domain synthesis consumes examples/domains; the witness adapter connects candidate observations to Rails execution. | Reference only. RubyVow keeps its own IR, contracts, and Rails integration checks; it does not substitute upstream objects for those layers. |
| `tools/verification_portfolio.rb`; `lib/rails_formal/verification_portfolio.rb` | Coordinates verification strategies and reports outcomes. | Reference only. RubyVow has its own CLI and acceptance routes; no caller imports the portfolio implementation. |
| `tools/run_spec_only_demo.rb`; `lib/rails_formal/understanding_debt_eval.rb` | Offline demo replays saved examples and reports answerability, scope, and stale-evidence cases. | Test/reference asset only. Its observed output is recorded in `docs/v00-baseline-capture.md`; it is not live inference or RubyVow proof evidence. |
| `test/neutral_rails_real_integration_test.rb`; `test/fixtures/rails_demo/neutral_rails_consumer` | Exercises an upstream neutral Rails consumer. | Comparison baseline only. RubyVow’s separate `test/fixtures/t12_rails_policy` and `test/conformance/T12_test.rb` cover its local route, Rack request, models, migration, database, reload, and policy mutation. |

## Verification evidence

The pinned checkout and baseline observations are recorded in `docs/v00-baseline-capture.md`. Focused adapter evidence is `test/conformance/T15_test.rb`; installed-gem dependency evidence is `test/base_suites/package_test.rb`. `test/docs_reuse_map_test.rb` binds this map’s pin, source paths, adapter, and test names to the current checkout so drift fails visibly.

To run the source-bound check, provide a clean Git checkout at the pinned revision through `RUBYLEMMA_ROOT`:

```sh
RUBYLEMMA_ROOT=/path/to/clean/rubylemma ruby test/docs_reuse_map_test.rb
```

The test requires Ruby, Minitest, Git, and the checkout’s tracked source files. It does not require Z3 or run upstream application code. Without the environment variable it skips with an explicit prerequisite message.

This map describes reuse boundaries, not an endorsement of the upstream project’s full verification claims. RubyVow’s Lean, K semantics, Rails lifecycle, and application-specific checks retain their own obligations.
