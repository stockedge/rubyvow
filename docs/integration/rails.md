# Runtime and Rails integration boundary

The runtime provider registry is explicit and lexical: call
`RubyVow::Runtime::Services.provide("Namespace::Clock" => Provider) { ... }`.
The innermost provider wins; `ensure` restores the previous stack after normal
return or exception. Bindings are isolated by the current Thread and Fiber,
and are not copied to another execution context. Calling an unprovided service
raises `RubyVow::Runtime::MissingService`. The registry does not replace Ruby
constants or claim to sandbox arbitrary Ruby code.

`RubyVow::Rails::Snapshot` accepts a source class plus an ordered explicit
attribute allowlist. `capture!` reads each named attribute once, rejects
missing attributes and non-nullable nils, copies supported primitive values,
and freezes the resulting value object. It does not traverse associations or
certify database consistency, authorization routing, or every path through a
Rails app. Rails itself is an optional host dependency; requiring this adapter
does not boot Rails, connect to a database, or start services.

`RubyVow::Rails::ActiveRecordTrace.capture` can wrap a block in the host
ActiveRecord transaction and collect `sql.active_record` notifications. The
supported SQL subset recognizes leading `SELECT`, `SHOW`, and `EXPLAIN` as
reads; common DML and DDL verbs as writes; and `BEGIN`, `COMMIT`, `ROLLBACK`,
`SAVEPOINT`, and `RELEASE` as transaction events. CTEs, `PRAGMA`, vendor
syntax, and unknown statements remain unknown. The fixed fixture
`test/fixtures/sql_effects.json` checks those labels against independent
expected values. This is runtime observation of one
block, not a complete read/write effect proof; it cannot establish behavior of
unexecuted paths, native calls, or work outside ActiveRecord notifications.
Exceptions are recorded and re-raised so the host transaction keeps its own
rollback behavior. The adapter does not add transaction wrapping to existing
Rails applications.

The runtime also includes `ResourceScope` (V29/V30 direction), `Result` and
`Option` value variants (RV31 direction), and structured `TaskScope` helpers
(RV32 direction). Resource acquisition uses declared dependencies, stable
topological order, and reverse cleanup; cleanup errors are collected while
remaining resources are still released. This cannot enforce linear ownership
or prevent an object alias from escaping. Task scopes join children and expose
cooperative cancellation tokens; they do not forcibly stop arbitrary Ruby
code, and they do not yet provide deterministic virtual-time replay. These
helpers are ordinary runtime APIs, not proof that the Ruby source meets those
rules.

The integration tests here exercise provider nesting, exception cleanup,
Fiber isolation, snapshots, SQL classification, resource cleanup, result
variants, and basic task behavior with synthetic objects. The T12 fixture runs
an independent Rails consumer with real Rack requests, SQLite migrations,
model records, Zeitwerk reloads, and an RSpec policy suite under the portable
Ruby 3.4 runtime. The contract reports `SMT_VALID` with Lean-valid and Z3-unsat
evidence, all eight fixture truth-table rows are checked, and an implementation
mutation is refuted. It is not kernel-checked `PROVED` and does not establish
source correspondence to the production policy.
