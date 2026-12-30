# RubyLemma adapter and V00 lock

RubyLemma is consumed as a read-only upstream checkout. The local pin is
`stockedge/rubylemma` commit `415f583d81b16fcb8185e1ba1e2969c956b95342`
(shallow checkout inspected 2026-12-30). The checkout is MIT licensed and its
`AGENTS.md` remains upstream guidance; no upstream files were changed.

`RubyVow::Adapters::RubyLemma` verifies the checkout HEAD before use, invokes
the selected upstream tool with an argv array, applies a timeout, keeps stdout
and stderr separate, parses JSON, checks required fields, and maps the process
exit code independently from the JSON `converged` field. A malformed report or
status/report disagreement is a protocol error. It does not mark candidates as
approved.

## Reuse map

| RubyLemma asset | RubyVow use | Disposition | Reason / limit |
|---|---|---|---|
| `tools/version_space_cegis.rb` and `lib/rails_formal/version_space_cegis.rb` | `infer` candidate observations | Direct CLI adapter | JSON report and process result are validated; version must match the pin. |
| `tools/recover_app_rules.rb` and `lib/rails_formal/app_rule_recovery.rb` | RSpec/model-derived candidates | CLI-only follow-up | Candidates carry origin and remain suggestions; no schema translation has been accepted yet. |
| `lib/rails_formal/domain_synthesis`, `rails_witness_adapter` | candidate execution mapping | Audit/reference | Not called until the adapter can preserve unknown and exception distinctions. |
| `tools/verification_portfolio.rb` | plan / regression inventory | Audit/reference | Portfolio is not a proof result. |
| `tools/run_spec_only_demo.rb` and understanding-debt evaluator | spec-only refusal behavior | Experiment only | A stored demo is not new verification. |
| `test/neutral_rails_real_integration_test.rb` and neutral app fixture | Rails integration baseline | Test asset | Must be replayed in an environment with the locked app dependencies. |
| RubyLemma Lean, Quint, PBT shrinkers, SQLite, native-extension tests | future audit index | Not reused as independent oracle | Shared implementation cannot independently validate itself. |

## Environment and experiment status

Host probe: CRuby `4.0.10` (`+PRISM`, x64-mingw-ucrt). Bundler `2.4.19` is
available through `ruby -S bundle`; standalone `bundle`, `rails`, and `sqlite3`
executables were not on PATH. An isolated bundle installation into `work/`
downloaded dependencies but stopped at the native extensions for bigdecimal
4.1.3 and sqlite3 2.6.0 because `make` is unavailable. No Ruby/Rails
compatibility pair is reported as fully tested from this host.

Commands requested for a complete V00 experiment, run from a disposable
checkout, are:

```text
ruby tools/run_spec_only_demo.rb
ruby tools/version_space_cegis.rb --allow-execution --spec test/fixtures/version_space/admin_policy.json --impl-file test/fixtures/version_space/admin_policy.rb --class AdminPolicy --method allowed?
ruby test/neutral_rails_real_integration_test.rb
```

The CEGIS example is restricted to the upstream synthetic fixture. Its expected
distinction is `admin=true, active=false`: `AdminPolicy` retains the admin-only
candidate, while `AdminAndActivePolicy` retains the conjunction. The
`RaisingAdminPolicy` fixture's exception must remain an observation failure.
The CLI's expected statuses are 0 converged, 1 not converged, and 2 invalid
input; malformed JSON, missing report fields, timeout, and abnormal exit are
distinct adapter failures.

Observed on the pinned disposable checkout: the spec-only demo exited 0 and
reported Q1 answerable from spec, Q2 unsupported, Q4 underspecified, and Q5
stale/violating the approved spec. The CEGIS command exited 1 with
`converged=false`, `status=unknown`, `stop_reason=unknown`, zero rounds, and
solver `z3` unavailable; it did not observe or distinguish the two candidates.
The same CEGIS fixture was then run through the adapter with the locally
extracted Z3 wheel executable (under `work/`): `AdminPolicy` converged with
candidate `admin`, `AdminAndActivePolicy` converged with candidate
`admin and active`, and `RaisingAdminPolicy` returned adapter status `unknown`
with upstream `runtime_error`, retaining both candidates after one failed
round. These are fixture-local candidate observations; the adapter never
labels them approved.
The neutral Rails integration test exited 1 before app execution because the
locked Rails 8.0.5.2, sqlite3 2.6.0, rspec-rails 8.0.5 and transitive gems were
missing locally. The isolated install attempt was blocked by the missing
native build tool. These are environment-blocked, not passing experiments.

## What this bridge does not establish

RubyLemma's CEGIS convergence is only convergence within its candidate space.
RSpec-derived constraints and observations do not become approved business
contracts. Upstream witnesses do not prove RubyVow IR semantics, Rails request
coverage, or database behavior. The current adapter supports the version-space
CLI only; candidate recovery and Rails witness APIs need versioned adapters and
negative protocol tests before they can contribute to a RubyVow result.
