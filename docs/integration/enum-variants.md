# Enum variant integration scope

[`RubyVow::Analysis::Enums.parse`](../../lib/rubyvow/analysis/enums.rb) reads
the current line-oriented `enum` declarations in `.rbv` files. The
[`frontend`](../../lib/rubyvow/frontend/source.rb) collects those declarations
from the selected `.rbv` dialect. A variant may be a tag without payload or carry
named `Integer`, `String`, or `Bool` fields. This subset does not include
generic payload types, nested refinement types, or arbitrary Ruby objects.

`Declaration#construct` requires the exact payload field set, rejects
duplicate normalized field names and wrong value types, and returns an
immutable `Variant`. The variant retains the enum definition digest. String
tag, enum-name, digest, and payload values are copied and frozen; this protects
the variant from later mutation of the caller's String. `Declaration#match`
checks the enum name and current definition digest, revalidates payload values,
and rejects a value built against an older declaration.

`analyze_match_source` handles direct `case` / `in` patterns for variants of
that enum. A payload-bearing variant pattern must bind every payload field,
using a local-variable binding for each field. A pattern for another enum,
unknown tag, duplicate tag, guarded-only tag, or missing tag does not provide
exhaustive coverage. The accepted shape is narrower than Ruby pattern
matching: nested destructuring, arbitrary predicates, and general payload
refinement are not modeled.

[`T25_test.rb`](../../test/conformance/T25_test.rb) contains the positive and
negative examples for constructors, payload immutability, all tags, guards,
duplicates, foreign patterns, incomplete payload bindings, and stale values.
These are focused runtime and analysis tests. They do not establish a kernel
proof or a guarantee for all generated enum consumers.
