# Quint state machines and concurrency fixture scope

## T32 / RV20

`test/conformance/T32_test.rb` requires explicit `RUBYVOW_RUBY` and
`RUBYVOW_QUINT` paths. Its temporary Rails application uses SQLite and creates
an actual Active Record order row for each of the 12 `(state, operation)` pairs
in Pending, Paid, Shipped, Cancelled × pay, ship, cancel. Rejected operations
must leave the row unchanged.

The gate checks the installed Quint version at runtime. For every state and
operation pair, it builds and runs a concrete Quint transition from that
fixture input, then compares both the resulting status and accepted/rejected
outcome to the actual Rails row and method return. The shipping invariant
includes an `everPaid` history bit, so a valid paid shipment is allowed.
Unpaid shipping and cancelled shipping are separate deterministic mutants.
Each mutant run is repeated with the same seed; the replay trace must be
nonempty and identical, with shortest lengths of one and two transitions.
The gate reports bounded simulation, not an inductive proof. It does not infer
a `via` projection from arbitrary Ruby source; the Rails comparison is an
explicit fixture adapter.

## T34 / RV22

`test/conformance/T34_test.rb` requires explicit `RUBYVOW_RUBY`, `GEM_HOME`,
`GEM_PATH`, and `RUBYVOW_PG_URL`. The URL must name a local scratch database
whose name begins `rubyvow_`. The harness creates a random schema and drops
only that schema on exit. It verifies Thread/Mutex, Fiber yield/resume, and
Ractor immutable transfer and move invalidation. Two PostgreSQL pool
connections synchronize after reading the same counter value to reproduce a
lost update; an atomic increment control retains both updates.

The lock cycle and scheduler cap are explicit finite controls. The scheduler
enumerates 20 interleavings of two three event streams, then confirms that a
cap of five reports `UNKNOWN:SEARCH_TRUNCATED`. This suite has no fairness or
progress assumptions. It does not claim that every Ruby memory model schedule
or arbitrary SQL isolation behavior has been checked.

Example environment for a dedicated local PostgreSQL cluster:

```powershell
$env:RUBYVOW_RUBY = '<portable-ruby>\bin\ruby.exe'
$env:RUBYVOW_QUINT = '<quint-install>\node_modules\.bin\quint.cmd'
$env:GEM_HOME = '<workspace>\work\pg-gem-home'
$env:GEM_PATH = "$env:GEM_HOME;<portable-ruby>\lib\ruby\gems\<ruby-api-version>"
$env:RUBYVOW_PG_URL = 'postgres://<local-db-user>@127.0.0.1:55463/rubyvow_conformance'
& $env:RUBYVOW_RUBY -I lib test\conformance\T32_test.rb
& $env:RUBYVOW_RUBY -I lib test\conformance\T34_test.rb
```

Start the local cluster with its dedicated workspace `pg_ctl` before T34 and
stop it after the gate. Do not point these tests at a shared or production
database. T32 does not need PostgreSQL.
