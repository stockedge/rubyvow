# V00 local baseline capture

This capture tool is an evidence collector for the V00 checklist in
`RubyVow-Agent`, sections 4 and 7. It does not modify `work/plan.json`, the
ledger, the locked dependencies, or the Rails fixture. Captures are explicitly
unreviewed and never approve V00.

## Run

Use the selected portable CRuby and the pinned read-only RubyLemma checkout:

```powershell
$env:RUBYLEMMA_ROOT = 'C:/path/to/clean/rubylemma'
$env:RUBYVOW_RUBY = 'C:/Ruby34-x64/bin/ruby.exe'
$env:RUBYVOW_Z3 = 'C:/path/to/locked/z3.exe'
$env:RUBYVOW_LEAN = 'C:/path/to/locked/lean.exe'
C:/Ruby34-x64/bin/ruby.exe work/capture-v00-baseline.rb `
  --output artifacts/v00-baseline-candidate.json
```

The command runs only the locked local app fixture and, if the pinned clean
RubyLemma checkout is supplied, RubyLemma's spec-only demo, CEGIS controls,
and neutral Rails integration test. Upstream runs use a selected set of
tracked files copied into a disposable checkout; the integration test creates
its SQLite database inside its own temporary app. It uses argv-based
subprocesses and a timeout. It does not install gems, update the pinned
checkout, connect to a database outside the temporary app, or change plan
state. A missing upstream checkout is `UNVERIFIED` and produces exit 3.

## Captured checks

- Upstream provenance compares the configured checkout's `origin`, exact
  locked SHA, and clean working tree. A missing checkout is unresolved; a dirty
  or wrong checkout is rejected.
- The environment probe runs the selected CRuby against the fixture's locked
  Rails dependencies and reports CRuby, platform, Bundler, Rails, SQLite, and
  RSpec Rails versions separately from the lock comparison.
- The unchanged app baseline copies the small T12 Rails fixture to a fresh
  temporary directory, executes real Rack requests against SQLite, checks the
  original fixture digest before and after, and confirms RubyVow was not
  loaded. The baseline cross-tenant administrator request must return 403 and
  leave the row pending. A same-tenant owner request must succeed. The fixture's
  intentionally unsafe policy mutant must allow the cross-tenant control; this
  is a sensitivity control, not an accepted policy result.
- Early RV37–RV42 soundness controls reject an empty `PROVED` aggregate (CLI
  exit 3) and keep contradictory external assumptions at `UNKNOWN` with
  `EXTERNAL_ASSUMPTIONS_PRESENT`. These are limited controls; they do not
  certify the RV37–RV42 milestones.
- RubyLemma experiment stdout, stderr, argv, exit codes, and timeout outcomes
  are retained. Successful process exits remain unreviewed observations; they
  do not approve a candidate rule.
- The upstream neutral Rails integration test records its own Minitest counts
  and asserts request statuses, persisted SQLite state, replay behavior, and
  audit events. It runs from the disposable tracked-file copy.

## Current local run

The measured environment is CRuby 3.4.13 on x64-mingw-ucrt, Bundler 2.6.9,
Rails 8.0.5.2, sqlite3 2.6.0, and RSpec Rails 8.0.5. All five values match
`bootstrap.lock.json` and the Rails fixture lock. The real-app baseline passed
in a disposable copy: cross-tenant administrator `403/pending`, same-tenant
owner `204/approved`, and unsafe-mutant control `204/approved`. The checked-in
fixture manifest was unchanged. The run also proved the process did not load
RubyVow.

The read-only RubyLemma checkout is pinned at revision
`415f583d81b16fcb8185e1ba1e2969c956b95342`. Its origin chain resolves to the
locked `stockedge/rubylemma` repository. The demo output matched its expected
answerable/unsupported/underspecified/stale markers. With the local Z3
executable, `AdminPolicy` converged to `admin`, `AdminAndActivePolicy`
converged to `admin and active`, and the raising implementation returned
`runtime_error` while retaining both candidates. These commands ran from a
temporary copy of tracked upstream files; the pinned checkout remained clean.
The observations remain candidate-only and unapproved.

The local test suite passed 11 runs and 57 assertions with no failures, errors,
or skips. Full `bin/bootstrap --profile full --format json` returned READY with
exit 0. The upstream neutral Rails integration test passed 1 run and 19
assertions with no failures, errors, or skips. The capture candidate is written
to ignored `artifacts/v00-baseline-candidate.json`. The report does not include
its own digest; calculate that externally with
`(Get-FileHash -Algorithm SHA256 artifacts/v00-baseline-candidate.json).Hash.ToLower()`.
The independent rerun matched all seven canonical-LF source-binding digests.
The report records exact source and lock bindings and has `approved=false` and
`plan_state_effect=NONE`. The report includes the test command, parsed
run/assertion/failure/error/skip counts, process exit code, full-profile
bootstrap command/report, and plan and ledger raw digests. It also records
canonical LF digests for line-ending-portable lock comparisons. Here the raw
lock digests differ from LF checkouts, while the canonical digests match:
bootstrap `f007192451ea6aaaf098a9be7e26f3ce4e4516a9cc4adf7f44bd734e4e7c95c5`,
upstream `d064b079896db003636e1d12fdeb3c23d4a6e52c43c7f5c279cdeb6c8258b552`.
Even a complete capture remains `CAPTURED_UNREVIEWED`; V00 stays TODO until an
independent review and plan evidence replay are recorded.

## Independent controls

`test/v00_baseline_capture_test.rb` checks a temporary Git checkout against a
synthetic lock revision, rejects dirty checkout state, verifies the native
runtime matrix, replays the unchanged Rails app controls in a temporary copy,
and confirms a separately mutated temporary policy is rejected by the baseline
control. Its own test result is not a V00 approval.
