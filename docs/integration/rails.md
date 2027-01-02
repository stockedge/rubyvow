# Runtime and Rails integration boundary

The runtime provider registry is explicit and lexical: call
`RubyVow::Runtime::Services.provide("Namespace::Clock" => Provider) { ... }`.
The innermost provider wins; `ensure` restores the previous stack after normal
return or exception. Bindings are isolated by the current Thread and Fiber,
and are not copied to another execution context. Calling an unprovided service
raises `RubyVow::Runtime::MissingService`. The registry does not replace Ruby
constants or claim to sandbox arbitrary Ruby code.

`RubyVow::Rails::Snapshot` accepts a source class, an ordered explicit
attribute allowlist, and an exact type map. For example,
`Snapshot.new(source_class: User, attributes: %i[id tenant_id admin],
types: { id: Integer, tenant_id: Integer, admin: :bool })`. `capture!` checks
the source type and each field type, reads each field once in declaration
order, copies supported immutable values, and freezes the result. Arrays and
hashes need recursive descriptors such as `[:array, Integer]` and
`[:hash, String, Integer]`. Nullable fields still need a declared type.

For ActiveRecord models, attributes must be real columns and already loaded;
association names are rejected from model metadata before a getter runs.
Partial records fail closed without lazy-loading omitted columns. Snapshot
capture does not certify that multiple fields came from one database version,
that the caller selected the correct record, or that every Rails request path
uses the policy. Field reads can execute application code or database work and
are not treated as pure. Rails itself remains an optional host dependency;
requiring this adapter does not boot Rails, connect to a database, or start
services.

`RubyVow::Runtime::ProofBinding.capture(target:, dependencies:)` creates an
in-process lease for explicitly named methods such as
`DocumentPolicy.allowed?` and `Snapshot::Value#method_missing`. It binds the
current class object, method definition identities, method lookup order, source
file bytes, loaded gem specifications and loaded feature bytes, and the
configured verifier environment. `guard(binding) { ... }` rechecks that lease
before dispatch and raises `StaleProofBinding` after a class reload, method
redefinition, prepend, listed callee change, loaded gem implementation change,
or verifier environment change. Unresolved or autoload-only targets remain
`UNKNOWN`. Bindings are in-process leases and do not survive a process restart.
They retain exact method identities while live; call `release!` when the lease
is no longer needed to drop those references. A released lease returns
`UNKNOWN` if checked again.
`capture_static(target:)` scans the loaded method source for direct calls to
RubyVow methods and binds each resolved target. An unresolved RubyVow method
call returns `UNKNOWN`. Calls through local values and non-RubyVow constants
are outside this scan and still need an explicit dependency list when relevant.
Dynamic or unlisted dispatch is not covered. Validation is an explicit check,
not continuous monitoring, so a change between validation and use can still
race. This runtime guard does not upgrade a static proof into a proof of all
application execution. The verified build command uses this scan for its
publication handler and rechecks the lease immediately before renaming staged
output into place.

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
Fiber isolation, typed snapshots, SQL classification, resource cleanup, result
variants, and basic task behavior with synthetic objects. The T12 fixture runs
an independent Rails consumer with real Rack requests, SQLite migrations,
model records, Zeitwerk reloads, and an RSpec policy suite under the portable
Ruby 3.4 runtime. After recording a no-gem baseline, its installed-gem stage
routes policy inputs through typed snapshots, checks that partial columns and
associations do not cause lazy reads, and confirms the flow after reload. The
contract reports `SMT_VALID` with Lean-valid and Z3-unsat
evidence, all eight fixture truth-table rows are checked, and an implementation
mutation is refuted. It is not kernel-checked `PROVED` and does not establish
source correspondence to the production policy.
