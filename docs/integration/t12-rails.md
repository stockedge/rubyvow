# T12 Rails policy counterexample

`test/conformance/T12_test.rb` checks the tenant/administrator policy with the
shared IR predicate and an independent eight-row truth table. Its isolated
Rails fixture has pinned Rails 8.0.5.2, sqlite3 2.6.0, and RSpec 8.0.5; the
test copies the app to a temporary directory, runs a real migration, sends Rack
requests against file-backed SQLite, reloads Zeitwerk policy/controller
constants, and runs the fixture's RSpec policy suite.

The fixture builds the current RubyVow gem locally and installs it into a
private temporary GEM_HOME. The no-gem baseline runs the original controller.
After installation, the harness rewrites the disposable app controller to
capture explicitly typed User and Document columns before passing immutable
snapshots to the unchanged policy. It separately rejects a partial ActiveRecord
row and an association capture without issuing a lazy SELECT, and checks the
snapshot path after Zeitwerk reload. It also validates the previous policy
proof binding after reload and confirms that the runtime guard rejects it before
dispatch. Baseline, gem-only, and contract-stage requests
must each return 403 and leave the document pending. The mutant that checks
`admin` before tenant equality returns 204 and changes the document to
approved for the cross-tenant administrator. The app explicitly uses
`RAILS_ENV=test`, allows `example.test`, and disables CSRF only in this
conformance controller so the POST reaches the authorization code.

The policy's Bool contract returns `SMT_VALID`; its obligation includes a valid
Lean proof and an `unsat` Z3 result. A separately parsed contract body is
evaluated against all eight rows of `document_policy_conformance.json`. A
mutant changes only the implementation expression to
`admin || (same_tenant && owner)`, preserves the postcondition, and is refuted
with the cross-tenant administrator witness. The result remains `SMT_VALID`,
not kernel-checked `PROVED`; it does not establish source correspondence
between the production Rails policy and the separate contract fixture.

To run with the preinstalled portable Ruby 3.4 stack:

```powershell
$env:RUBYVOW_RUBY = '<portable-ruby>\bin\ruby.exe'
$env:RUBYVOW_Z3 = (Resolve-Path '..\..\work\z3_solver\z3_solver-5.3.3.0.data\data\bin\z3.exe').Path
ruby test/conformance/T12_test.rb
```
