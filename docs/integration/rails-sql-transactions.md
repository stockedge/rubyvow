# Rails SQL and transaction integration scope

The optional real Rails integration fixtures run in a temporary app and use the
workspace's isolated Ruby 3.4 / Rails 8 / SQLite installation. They exercise
ActiveRecord against a file-backed SQLite database and compare results with
explicit fixture expectations.

`test/integration/rv18_relations_integration_test.rb` covers SQLite and optional
PostgreSQL `where` with
`NULL`, inner joins with duplicate rows, `merge`, `find_by` with multiple
matches and no match, `exists?`, `count`, `pluck`, `to_a`, and the point at
which a lazy relation emits a SELECT when the relation is materialized inside
the capture block. Constructing a lazy relation alone does not produce a query
event, and work outside the block is not included. The
[`ActiveRecordTrace.capture`](../../lib/rubyvow/rails/active_record.rb) adapter
records each `sql.active_record` notification in execution order with
statement class, SQL, cached status, and typed bind names. Bind digests are
recorded by default; callers may opt in to primitive post-cast bind values for
controlled test fixtures. Unsupported SQL classes, bind objects, or bind
values make the observation incomplete. A parameterized string
containing SQL syntax is checked to remain a single bound value and return no
outsider rows. Its tenant-filter mutation removes the
tenant predicate and has an explicit outsider-row counterexample. The same
fixture records are loaded into `RubyVow::IR::Relational`; the test compares
the typed IR’s results with both ActiveRecord adapters. It includes range
predicates, primary/unique/foreign-key and NOT NULL controls, and constant
`update_all` assignments.

`test/integration/rv19_transactions_integration_test.rb` covers a real commit, rollback
from an ordinary exception, explicit `ActiveRecord::Rollback`, `after_commit`
observation, `update_all`, an SQL notification trace, and an external IO marker
that remains after a transaction rollback. The trace only describes SQL
observed during the wrapped block.

`test/conformance/T30_test.rb` is the dual-adapter gate for the SQLite and
PostgreSQL relation fixtures, typed relational IR controls, and the separate
finite Lean relation model. It requires explicit Ruby/gem paths and a local
scratch PostgreSQL database with the `rubyvow_*` prefix. Its SQL fixture
compares selected relation results and typed binds; the Lean tenant model is
independent of the ActiveRecord lowering. A T30 run is finite test evidence,
not proof that every ActiveRecord relation, SQL dialect, schema, or tenant
policy maps to the IR.

The PostgreSQL branches are opt-in through `RUBYVOW_PG_URL`. They were also run
against a temporary local PostgreSQL 16.16 cluster in `work/`, using fresh
databases `rubyvow_rv18` and `rubyvow_rv19`. These runs compare only the listed
fixture cases; they do not establish all required SQL semantics for every table
schema, collation, implicit cast, default scope, concurrent transaction, or
ActiveRecord adapter. The integration suite must not label RV18 or RV19 fully
verified from these finite fixtures.

The conformance gates `test/conformance/T30_test.rb` and `T31_test.rb` require a
local PostgreSQL URL plus explicit Ruby and gem paths. They fail if PostgreSQL
configuration is missing, and reject non-loopback hosts or database names
outside the `rubyvow_*` scratch prefix. The lower-level integration tests can
still be run for SQLite-only development. Do not use the conformance gate until
the configured database was created in a disposable local cluster.

`test/integration/rv18_relational_model_test.rb` proves a generic list/filter
tenant property in Lean and proves an omitted-tenant-filter counterexample. It
also submits a false theorem control and confirms the Lean checker rejects its
`sorryAx` error placeholder. This is an independent relation-model proof; it
does not prove that either ActiveRecord adapter lowers SQL to that model.

To reproduce the local PostgreSQL setup, download the official EDB Windows
binaries ZIP to `work/`, verify it against the adjacent `.sha256` file, and
extract it under `work/postgres16`. Initialize a new data directory and start
the server on an unused local port. The test process needs the isolated `pg`
gem in `GEM_HOME`/`GEM_PATH` and the PostgreSQL `bin` directory on its process
`PATH`. Set `RUBYVOW_RUBY` to the isolated Ruby 3.4 executable and set
`RUBYVOW_PG_URL` to a database created in that temporary cluster. Run only the
named RV18/RV19 integration files. Stop that cluster with its matching `pg_ctl`
after the runs; no global install or existing database is used.

The tested archive was `postgresql-16.16-1-windows-x64-binaries.zip` from
`https://get.enterprisedb.com/postgresql/`, SHA-256
`5c0d06f3d26a929ecb36dd931409f1e51a4181355794a259b90aae8bffc57a9f`. PowerShell
`Expand-Archive` did not materialize `pgsql/share` on this host, so `tar -xf
work/postgresql-16.16-1-windows-x64-binaries.zip -C work/postgres16 pgsql/share`
was used before `initdb`. The precompiled `pg` gem was version 1.6.2,
`x64-mingw-ucrt`, installed under `work/pg-gem-home`.
