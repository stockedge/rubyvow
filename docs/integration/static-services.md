# Static service and resource manifest checks

`RubyVow::Analysis::Services.analyze(manifest)` checks a normalized manifest
with `services`, `providers`, `scopes`, `resource_paths`, and `task_scopes`.
The manifest is expected from a future source frontend. This checker does not
parse Ruby, so a successful result is scoped to the supplied manifest and
does not show that source declarations, call edges, or control-flow paths were
lowered completely. Its schema 3 result sets `complete` to false and uses
`TESTED`, `REFUTED`, or `UNKNOWN`; it never emits `PROVED`.

Service operation comparison checks that operation sets match and decides
precondition and postcondition implication for conjunctions of identical
opaque atoms. Unsupported formulas remain `UNKNOWN`; the checker does not
claim a general expression solver. Declared effect sets are compared by
inclusion. Provider dependency edges are checked for unknown names and cycles. A supply scope removes needs for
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
and await violations. T41 runs a real Rails/SQLite service fixture through
three providers and two wrappers, then checks provider cycles, authority-root
and precondition-refinement controls. T42 checks cleanup on normal, return,
break, next, exception, and cancellation traces. The
runtime `ResourceScope` runs every registered release in reverse acquisition
order and keeps release failures as evidence beside a primary exception.

`Runtime::ResourceScope` accepts provider definitions with `name`, optional
`service`, `needs`, `acquire`, `release`, optional `wrapper_for`, and optional
authority `root`. A wrapper must name its target in `needs`; it receives the
target instance and the dependency view in `acquire`. `service(name)` returns
the outermost provider in that explicit wrapper chain. `allowed_roots` rejects
providers that introduce an undeclared authority root. Scope exit releases
only successful acquisitions, in reverse topological order.

T44 exercises `TaskScope` cancellation, await-once behavior, joins before
provider release, and both `VirtualScheduler` and `SchedulerReplay`. The
virtual scheduler records logical input, service, and task events with virtual
time, seed, and program digest. Its bounded queue and explicit external-event
path return `UNKNOWN` when a trace cannot be replayed deterministically. The
real scheduler recorder executes Ruby threads, records task events, and can
compare a later execution against the complete saved event list. A differing
OS schedule returns `UNKNOWN`; it does not claim deterministic replay. Task
cancellation is cooperative: its bound is the next explicit token checkpoint,
with no wall-clock bound or forced interruption of arbitrary Ruby code.

`RubyVow::Analysis::TraceProperties` checks the four finite history properties
used by T45. Safety checks submitted states and labels a submitted finite state
set `BOUNDED`, never a proof of all reachable states. Progress records each
request's deadline and reports `UNKNOWN` when the supplied trace ends before
the deadline; conformance compares
the submitted model and observed event lists in both directions; and
linearizability enumerates sequential orders that respect real-time precedence
for up to eight completed calls. Its report includes the real-time precedence
pruning certificate and order cutoff. Input digests bind each report to the
exact submitted trace, and replay recomputes the cutoff, pruning and result.
Missing completions and search-bound hits are `UNKNOWN`. These checks are
trace-scoped and do not prove fairness, unbounded progress, or universal
source-to-model correspondence.
