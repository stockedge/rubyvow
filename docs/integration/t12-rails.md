# T12 Rails policy counterexample

`test/conformance/T12_test.rb` checks the tenant/administrator policy with the
shared IR predicate and an independent eight-row truth table. Its isolated
Rails fixture has pinned Rails 8.0.5.2, sqlite3 2.6.0, and RSpec 8.0.5; the
test copies the app to a temporary directory, runs a real migration, sends Rack
requests against file-backed SQLite, reloads Zeitwerk policy/controller
constants, and runs the fixture's RSpec policy suite.

The fixture builds the current RubyVow gem locally and installs it into a
private temporary GEM_HOME. Baseline, gem-only, and contract-stage requests
must each return 403 and leave the document pending. The mutant that checks
`admin` before tenant equality returns 204 and changes the document to
approved for the cross-tenant administrator. The app explicitly uses
`RAILS_ENV=test`, allows `example.test`, and disables CSRF only in this
conformance controller so the POST reaches the authorization code.

The contract-stage check currently returns `ERROR` with `UNSUPPORTED_TYPES`
and `NO_VERIFIED_TARGET`: the frontend does not yet support the policy's Bool
signature. The test asserts that the contract is rejected and never verified.
This establishes rejection and concrete mutation behavior, not a verified
policy contract; T12 remains incomplete as a formal source-to-Rails proof.

To run with the preinstalled portable Ruby 3.4 stack:

```powershell
$env:RUBYVOW_RUBY = 'C:\Ruby34-x64\bin\ruby.exe'
ruby test/conformance/T12_test.rb
```
