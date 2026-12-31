# RV19 transaction contract checks

RubyVow keeps `ensures`, `ensures_commit`, and `ensures_rollback` as distinct
obligations. Commit and rollback clauses are tied to the matching exit; a
normal method postcondition does not satisfy either clause by itself.
Transaction clauses use the cumulative RubyVow 1.2 dialect, so the checked
`.rbv` source begins with `# rubyvow: 1.2` (or the later `2.0` dialect marker).

The supported source model is intentionally narrow. It accepts one block-form
transaction on one declared model class, typed `create!` fields or
`new(...).save!`, a scalar result expression, and an explicit
`raise ActiveRecord::Rollback` for the rollback path. The model takes a
declared SQLite or PostgreSQL adapter label, one connection, an isolation
level, and one `IR::Relational::Schema`;
it does not open a database connection. Foreign keys,
unknown calls, multi-table operations, dynamic SQL, and unsupported control
flow stay `UNKNOWN`.

```ruby
require "rubyvow"

schema = RubyVow::IR::Relational::Schema.new(
  name: "Ledger",
  columns: { "value" => { type: "Integer", nullable: false } },
  primary_key: nil
)
model = RubyVow::Verification::TransactionDatabaseModel.new(
  adapter: "sqlite3",
  isolation: "serializable",
  model_class: "Ledger",
  schema: schema
)

report = RubyVow::Core.check(
  "app/ledger.rbv",
  transaction_model: model,
  transaction_input: { "value" => 7 }
)
```

The concrete input must satisfy the method's `requires` clauses. A satisfying
model replay is `TESTED`; a falsifying witness is `REFUTED`. Both report the
schema digest, input, attempted writes, post-exit rows, and external I/O events.
The model is not a database execution: evidence records `runtime_execution:
false`, and the result never becomes `PROVED`. The model and input digests are
added to the schema-3 input manifest and run identity. Without an explicit
model and input, transaction postconditions remain `UNKNOWN`.

The separate T31 integration harness exercises real SQLite and PostgreSQL
transactions, including commit callbacks, ordinary exception rollback,
explicit rollback, attempted-write notifications, and external I/O that
persists across rollback. That runtime comparison is reported separately from
the source-derived finite-model replay. PostgreSQL acceptance requires the
isolated local scratch database configured for T31.
