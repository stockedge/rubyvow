# Rails SQL and transaction integration scope

The optional real Rails integration fixtures run in a temporary app and use the
workspace's isolated Ruby 3.4 / Rails 8 / SQLite installation. They exercise
ActiveRecord against a file-backed SQLite database and compare results with
explicit fixture expectations.

`test/integration/rv18_sqlite_partial_test.rb` covers SQLite `where` with
`NULL`, inner joins with duplicate rows, `merge`, `find_by` with multiple
matches and no match, `exists?`, `count`, `pluck`, `to_a`, and the point at
which a lazy relation emits a SELECT. Its tenant-filter mutation removes the
tenant predicate and has an explicit outsider-row counterexample.

`test/integration/rv19_sqlite_partial_test.rb` covers a real commit, rollback
from an ordinary exception, explicit `ActiveRecord::Rollback`, `after_commit`
observation, `update_all`, an SQL notification trace, and an external IO marker
that remains after a transaction rollback. The trace only describes SQL
observed during the wrapped block.

These are integration tests, not relational proofs. They do not establish the
required SQL semantics for PostgreSQL, arbitrary tables, all schema constraints,
collations, implicit casts, default scopes, concurrent transactions, or every
ActiveRecord adapter. Acceptance must not label RV18 or RV19 verified from these
SQLite runs. No PostgreSQL server or isolated `initdb` fixture was available in
the local environment during this run.
