# Static service and resource manifest checks

`RubyVow::Analysis::Services.analyze(manifest)` checks a normalized manifest
with `services`, `providers`, `scopes`, `resource_paths`, and `task_scopes`.
The manifest is expected from a future source frontend. This checker does not
parse Ruby, so a successful result is scoped to the supplied manifest and
does not show that source declarations, call edges, or control-flow paths were
lowered completely. Its schema 3 result sets `complete` to false and uses
`TESTED`, `REFUTED`, or `UNKNOWN`; it never emits `PROVED`.

Service operation comparison checks that the operation sets match, accepts
only byte-normalized identical preconditions and postconditions, and compares
declared effect sets by inclusion. A different formula returns `UNKNOWN`
because this layer has no implication solver. Provider dependency edges are
checked for unknown names and cycles. A supply scope removes needs for
services that it supplies, then propagates transitive provider reads, writes,
failures, unknown effects, and remaining needs. The effect declaration at that
supply point must include those propagated effects. Authority roots are
explicitly listed in the scope.

`resource_paths` is a list of path traces containing `acquire`, `use`, `move`,
`release`, `defer`, `errdefer`, and `scope_exit` events. The checker catches
leaks, double consumption, use after consumption, invalid moves, and cleanup
that runs on the wrong exit. `task_scopes` is a trace of `fork`, `await`,
`join`, and `scope_exit`; it checks a positive task limit, one await, no
unjoined child, and no escaped handle. Both are bounded trace checks over
submitted events. They do not prove that a Ruby frontend found every path or
that runtime effects match the trace.

Negative fixtures under `test/fixtures/services_analysis/` cover a transitive
undeclared write, double release, and child-task escape. Unit tests also cover
provider cycles, acquire/release pairing, move/defer handling, and task limit
and await violations.
