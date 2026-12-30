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
C:/Ruby34-x64/bin/ruby.exe work/capture-v00-baseline.rb `
  --output work/evidence/v00-baseline-candidate.json
```

The command runs only the locked local app fixture and, if the pinned clean
RubyLemma checkout is supplied, RubyLemma's spec-only demo and CEGIS against
its `admin_policy` fixture. It uses argv-based subprocesses, a timeout, and
temporary copies for app execution. It does not install gems, update a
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

The local test suite passed 7 runs and 33 assertions with no failures, errors,
or skips. The capture candidate is written to ignored
`artifacts/v00-baseline-candidate.json`; its machine-recorded SHA-256 and
experiment outcomes belong to that local report. It records exact source and
lock bindings and always has `approved=false` and `plan_state_effect=NONE`.
Even a complete capture remains `CAPTURED_UNREVIEWED`; V00 stays TODO until an
independent review and plan evidence replay are recorded.

## Independent controls

`test/v00_baseline_capture_test.rb` checks a temporary Git checkout against a
synthetic lock revision, rejects dirty checkout state, verifies the native
runtime matrix, replays the unchanged Rails app controls in a temporary copy,
and confirms a separately mutated temporary policy is rejected by the baseline
control. Its own test result is not a V00 approval.
