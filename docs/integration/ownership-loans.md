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
external alias. The checker reports `TESTED` only for those normalized IR
events. The ordinary Ruby frontend does not infer or prove ownership from
arbitrary Ruby source, and dynamic external alias behavior remains `UNKNOWN`.
