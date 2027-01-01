# Quint state machines and concurrency fixture scope

## T32 / RV20

`test/conformance/T32_test.rb` requires explicit `RUBYVOW_RUBY` and
`RUBYVOW_QUINT` paths. Its temporary Rails application uses SQLite and creates
an actual Active Record order row for each of the 12 `(state, operation)` pairs
in Pending, Paid, Shipped, Cancelled × pay, ship, cancel. Rejected operations
must leave the row unchanged.

The gate checks the installed Quint version at runtime. Its input is the
literal `OrderFlow` source in `test/conformance/fixtures/T32_order_flow.rb`.
The restricted parser reads the state/operation lists and transition table
without evaluating source, then generates each concrete Quint case. The Rails
fixture loads that same source and executes `OrderFlow.apply` against an
actual Active Record row. For all 12 state/operation pairs, the gate compares
status, payment history, and accepted/rejected outcome. The shipping invariant
includes an `everPaid` history bit, so a valid paid shipment is allowed.
Unpaid shipping and cancelled shipping are injected into copies of the source
table. Rails probes load those mutated files and must reach the invalid
shipping state; Quint models generated from the same mutated sources must
produce deterministic counterexamples.
Each mutant run is repeated with the same seed; the replay trace must be
nonempty and identical, with shortest lengths of one and two transitions.
The gate reports bounded simulation, not an inductive proof. It does not infer
a `via` projection from arbitrary Ruby source. The parser rejects syntax or
table shapes outside this fixture subset.

## T34 / RV22

`test/conformance/T34_test.rb` requires explicit `RUBYVOW_RUBY`, `GEM_HOME`,
`GEM_PATH`, and `RUBYVOW_PG_URL`. The URL must name a local scratch database
whose name begins `rubyvow_`. The harness creates a random schema and drops
only that schema on exit. It runs
[`rv22_concurrency_integration_test.rb`](../../test/integration/rv22_concurrency_integration_test.rb)
against the configured runtime and database. The fixture checks Thread/Mutex,
Fiber yield/resume and a fixed Fiber interleaving, Ractor immutable transfer
and move invalidation, and a PostgreSQL race using two distinct pool
connections. Both connections read the same counter before release, producing
a lost update; a concurrent atomic SQL increment retains both updates.

[`ConcurrencyModel`](../../lib/rubyvow/runtime/concurrency_model.rb) enumerates
submitted per-actor event streams in order. The fixture checks 20 schedules
for two three-event streams and all 6 read/write interleavings for two actors,
then replays a lost-update witness on real Ruby threads one event at a time.
The replay compares the observed trace with the witness and reports the
resulting shared value. A supplied access trace is audited for a common lock;
the fixture also records a real opposing Mutex lock request with `try_lock` so
it can inspect a bounded cycle without hanging. A schedule cap of five must
return `UNKNOWN:SEARCH_TRUNCATED`, never a complete result.

These are finite schedule and fixture checks. They do not prove all Ruby
memory-model schedules, fairness, arbitrary thread programs, or general SQL
isolation behavior. A unit pass of
[`concurrency_model_test.rb`](../../test/runtime/concurrency_model_test.rb)
does not replace T34's two-connection PostgreSQL control. The repository docs
do not claim a retained successful T34 run unless its explicit environment
and no-skip output are recorded separately.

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
