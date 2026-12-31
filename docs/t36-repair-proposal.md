# T36 repair proposal

`bin/t36-propose-repair` builds an in-memory policy repair candidate from the checked-in Rails policy fixture. The command binds the RSpec examples, RBS contract, migration schema, RubyVow contract, dependency lock and conformance truth table by digest. It replays the RSpec cases before and after the candidate, checks the contract with the configured Z3 executable and reruns the finite security partitions.

The report always keeps `approved: false`, `diff_accepted: false` and `proof_status: NOT_PROVED`. The command never writes the candidate into the fixture. A zero exit code means a proposal was produced and its local checks passed; it does not mean the diff or contract was accepted. Multiple matching expressions are reported as an ambiguity even when a deterministic tie-break selects one for review.

Use the exact Ruby and dependency versions recorded in `test/fixtures/t12_rails_policy/Gemfile.lock`. Set `GEM_HOME` and `RUBYVOW_T36_GEM_HOME` to the isolated gem home that contains those RSpec and RBS dependencies, include the Ruby 3.4 default gem path in `GEM_PATH`, and set `RUBYVOW_Z3` to the configured executable. Then run:

```powershell
$env:GEM_HOME = (Resolve-Path 'work/t36-rspec-pinned').Path
$env:GEM_PATH = "$env:GEM_HOME;C:/Ruby34-x64/lib/ruby/gems/3.4.0"
$env:RUBYVOW_T36_GEM_HOME = $env:GEM_HOME
$env:RUBYVOW_Z3 = 'C:/path/to/z3.exe'
$env:RUBYVOW_RUBY = 'C:/Ruby34-x64/bin/ruby.exe'
C:/Ruby34-x64/bin/ruby.exe bin/t36-propose-repair
C:/Ruby34-x64/bin/ruby.exe bin/acceptance --suite synthesis
```

The named `synthesis` acceptance suite includes the provenance-bound T36 test. Without the pinned gem home and solver, that test is skipped and the suite remains incomplete; the tool does not substitute another RBS or RSpec version.

The candidate run checks the source-level schema and finite policy behavior. It does not boot Rails or connect to a database, and it does not provide independent contract-owner approval.
