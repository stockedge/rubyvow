# Ownership and loan IR scope

`RubyVow::Analysis::Ownership` checks an explicit typed reference-graph IR. Its
input operations construct graphs, transfer an owner, deep-copy a graph, create
and end shared or mutable loans, create aliases only through live loan views,
read or write through a binding, capture a binding in a closure, and describe
an external alias boundary. It tracks nested object identities so a loan on a
parent conflicts with an overlapping child loan.

`test/conformance/T29_test.rb` covers shared reads, a later read loan after an
exceptional scope exit, deep-copy separation, use after move, nested alias
conflicts, duplicate mutable borrowing, closure escape, and an uncontracted
external alias. It also exercises `RubyVow::Analysis::SourceOwnership` on
actual parsed methods in dialect 1.2 or 2.0. That adapter independently recovers
the full method body from the source, reparses it with Prism, and derives graph
events for literal Hash/Array construction, typed `owned`/`readonly`/`immutable`
parameters, local moves, `move x` arguments to a same-source verified owned
parameter, `deep_copy`, explicit `drop`, `borrow`/`borrow mut` blocks, nested
verified-class constructors, nested reads/writes, and bounded `if` branches.
Each feasible branch is checked separately. A terminal `return` or `raise`
stops that branch's shared suffix while other fallthrough branches are still
checked. Borrow cleanup is applied on exceptional exit; selected `begin` /
`rescue` / `ensure` cases propagate exceptions to the nearest matching rescue
and account for ensure events before a terminal exit. A returned or
closure-captured view is refuted. Dynamic raises, calls outside the supported
source subset, moves to unverified sinks, unknown conditions, and unsupported
syntax return `UNKNOWN`.

`TESTED` is bounded ownership analysis evidence. It is not a kernel proof or a
claim about ordinary Ruby runtime aliasing. An `owned` method parameter is an
explicit boundary assumption, recorded in the result; the adapter does not
prove that every caller satisfies that type. Array and Hash parameters have
opaque contents, so nested alias and deep-copy claims on them remain `UNKNOWN`.
The verified-class constructor subset requires every declared field and only
checks literal field values. Rescue matching and branch traversal handle the
tested Prism shapes; this is not a complete Ruby exception or control-flow
semantics. The lower-level IR checker remains available for explicit
reference-graph tests. See [T29 source cases](../../test/conformance/T29_test.rb)
and the [ownership implementation](../../lib/rubyvow/analysis/source_ownership.rb).
