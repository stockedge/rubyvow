# Generic service instantiations

`verify` accepts generic method instantiations from a sibling JSON manifest. For `orders.rbv`, the manifest path is `orders.services.json`. Its bytes are included in the report input manifest, so editing either file makes prior evidence stale.

The supported service adapter currently covers an `Integer` implementation of a `compare` operation with explicit reflexivity and transitivity laws. The Ruby implementation must be a parsed, verified method with two integer parameters and a supported pure arithmetic expression. The source-to-Lean adapter currently handles subtraction and equivalent addition of a unary-negated second parameter, including renamed parameters. Other service shapes remain `UNKNOWN`.

Example generic method:

```ruby
# rubyvow: 2.0
verified def self.pick[T: ComparableService](left: T, right: T) -> T
  pure
  ensures result == left
  left
end

verified def self.compare(left: Integer, right: Integer) -> Integer
  pure
  ensures result == left - right
  left - right
end
```

The manifest has schema 1 and one binding for each concrete constrained type:

```json
{
  "schema": 1,
  "bindings": [
    {
      "method_target": ".pick",
      "type_parameter": "T",
      "type": "Integer",
      "service": {
        "name": "ComparableService",
        "operation": "compare",
        "operations": {
          "compare": {
            "parameters": [
              { "name": "left", "type": "T" },
              { "name": "right", "type": "T" }
            ],
            "return_type": "Integer",
            "requires": [],
            "ensures": ["result == left - right"],
            "effects": { "reads": [], "writes": [], "fails": [] }
          }
        },
        "implementations": {
          "Integer": {
            "compare": {
              "parameters": [
                { "name": "left", "type": "Integer" },
                { "name": "right", "type": "Integer" }
              ],
              "return_type": "Integer",
              "requires": [],
              "ensures": ["result == left - right"],
              "effects": { "reads": [], "writes": [], "fails": [] },
              "termination": "checked",
              "source_binding": {
                "target": ".compare",
                "source_digest": "<SHA-256 of orders.rbv bytes>",
                "body_digest": "<SHA-256 of parsed compare body>",
                "contract_digest": "<SHA-256 of parsed compare contract>",
                "source_body": "left - right",
                "parameter_names": ["left", "right"]
              },
              "law_evidence": {
                "laws": ["reflexivity", "transitivity"],
                "lean_function": "rubyvow_compare_Integer",
                "lean_source": "import Std\ndef rubyvow_compare_Integer (x y : Int) : Int := x - y\ntheorem rubyvow_law_reflexivity (x : Int) : rubyvow_compare_Integer x x = 0 := by simp [rubyvow_compare_Integer]\ntheorem rubyvow_law_transitivity (x y z : Int) (hxy : rubyvow_compare_Integer x y ≤ 0) (hyz : rubyvow_compare_Integer y z ≤ 0) : rubyvow_compare_Integer x z ≤ 0 := by unfold rubyvow_compare_Integer at *; omega"
              }
            }
          }
        }
      }
    }
  ]
}
```

Generate `source_binding` from the source parsed by RubyVow; it binds the implementation target, source digest, body digest, contract digest, body expression, and parameter names:

```ruby
require 'digest'
require 'json'
require 'rubyvow/core'

source = File.binread('orders.rbv')
parsed = RubyVow::Frontend::Source.new('orders.rbv', source).parse
implementation = parsed.methods.find { |method| method[:target] == '.compare' }
binding = RubyVow::Core.generic_method_source_binding(
  implementation,
  Digest::SHA256.hexdigest(source)
)
```

`verify orders.rbv` checks the instantiated method contract and service operation, compares the service operation contract and effects with the parsed concrete method, and replays Lean proofs for the exact source-derived operation expression, reflexivity, and transitivity. The service obligations remain `CONDITIONAL` because Ruby-to-Lean implementation correspondence is still an explicit trusted assumption. Missing evidence stays `UNKNOWN`; stale implementation bindings produce an explicit `UNKNOWN` generic obligation with a stable key. Other binding, contract, claim, status, artifact, or proof-reference mismatches are rejected.

The isolated EvidenceChecker process runs generic service replay from the `.rbv` source and sibling manifest. It reconstructs each service obligation and reruns each specialized generic method check; it compares the full row set, input and artifact digests, evidence fields, and proof references. A report cannot omit generic rows or attach evidence to an unknown row. The replay result for valid generic service evidence remains `UNKNOWN` overall because the service-to-Ruby correspondence and service assumptions are conditional, even when the Lean artifacts pass kernel replay.

Unconstrained type variables have a separate small proof path. A pure method with one unconstrained type variable, all parameters and the return type equal to that variable, a body that returns one parameter directly, and postconditions that equate the result to that parameter can receive a polymorphic Lean proof:

```ruby
# rubyvow: 1
verified def self.identity[T](value: T) -> T
  pure
  ensures result == value
  value
end
```

The proof quantifies over the type and values, so it does not depend on an integer instantiation. Isolated replay derives the projection and theorem from the source, checks the exact theorem with Lean, and verifies artifact references. Calls such as `value()`, arithmetic, blocks, constrained variables, mismatched types, or other postcondition forms stay `UNKNOWN`. A valid row is kernel checked; a whole report can still remain `CONDITIONAL` when separate source translation obligations are outside the checked subset.

`check` remains solver-free. It performs frontend and static checks without asserting that the service laws have been proved. Missing instantiations and unsupported service shapes remain `UNKNOWN`; they do not become proof claims. The deterministic acceptance `t47` suite runs both the generic service conformance tests and the independent replay regressions, and is included in `--all`.
