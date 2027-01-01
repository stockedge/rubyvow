# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow/analysis/source_effects"

class SourceEffectSoundnessTest < Minitest::Test
  def analyze(source, target)
    RubyVow::Analysis::SourceEffects.analyze(source, target: target, declared_effects: {}, external_effects: {})
  end

  def test_non_call_effectful_operations_are_unknown_with_call_chains
    source = <<~RUBY
      class Worker
        def run
          @state = `touch /tmp/side-effect`
          yield
          super
        end
      end
    RUBY
    result = analyze(source, "Worker#run")
    assert_equal "UNKNOWN", result.fetch("status")
    reasons = result.fetch("unresolved_calls").map { |call| call.fetch("reason") }
    assert_includes reasons, "state access is unresolved"
    assert_includes reasons, "command execution is unresolved"
    assert_includes reasons, "yield target is unresolved"
    assert_includes reasons, "super dispatch is unresolved"
    result.fetch("unresolved_calls").each do |call|
      assert_equal ["Worker#run", call.fetch("call")], call.fetch("chain")
    end
  end

  def test_default_argument_effects_are_included
    source = <<~RUBY
      class Worker
        def run(value = External.prepare)
          value
        end
      end
    RUBY
    result = analyze(source, "Worker#run")
    assert_equal "UNKNOWN", result.fetch("status")
    assert_equal "External.prepare", result.dig("unresolved_calls", 0, "call")
    assert_equal ["Worker#run", "External.prepare"], result.dig("unresolved_calls", 0, "chain")
  end

  def test_repeated_method_definition_is_unknown
    source = <<~RUBY
      class Worker
        def run; end
        def run; end
      end
    RUBY
    result = analyze(source, "Worker#run")
    assert_equal "UNKNOWN", result.fetch("status")
    assert_equal "ambiguous method definition", result.dig("unresolved_calls", 0, "reason")
  end

  def test_duplicate_contract_ids_are_rejected_even_if_one_record_is_revoked
    source = "class Worker; def run; Ledger.write; end; end"
    empty = { needs: [], reads: [], writes: [], fails: [] }
    external = {
      "Ledger.write" => { id: "same-id", effects: empty, dependencies: [], approved: true, revoked: false },
      "another-name" => { id: "same-id", effects: empty, dependencies: [], approved: true, revoked: true }
    }
    result = RubyVow::Analysis::SourceEffects.analyze(source, target: "Worker#run", declared_effects: {}, external_effects: external)
    assert_equal "UNKNOWN", result.fetch("status")
    assert_match(/ambiguous trusted contract id/, result.dig("contract_errors", 0, "reason"))
  end

  def test_missing_dependency_id_is_not_resolved_through_external_key_alias
    source = "class Worker; def run; Ledger.write; end; end"
    empty = { needs: [], reads: [], writes: [], fails: [] }
    external = {
      "Ledger.write" => { id: "root", effects: empty, dependencies: ["hidden-key"], approved: true, revoked: false },
      "hidden-key" => { id: "different-id", effects: empty, dependencies: [], approved: true, revoked: false }
    }
    result = RubyVow::Analysis::SourceEffects.analyze(source, target: "Worker#run", declared_effects: {}, external_effects: external)
    assert_equal "UNKNOWN", result.fetch("status")
    assert_match(/missing transitive contract dependency: hidden-key/, result.dig("contract_errors", 0, "reason"))
  end

  def test_unknown_effect_fields_are_rejected
    source = "class Worker; def run; Ledger.write; end; end"
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#run", declared_effects: {},
      external_effects: { "Ledger.write" => { needs: [], reads: [], writes: [], fails: [], nondeterministic: true } }
    )
    assert_equal "UNKNOWN", result.fetch("status")
    assert_match(/invalid external effect contract/, result.dig("unresolved_calls", 0, "reason"))
  end

  def test_dynamic_class_definition_can_redefine_a_known_target
    result = analyze("class Worker; def run; end; define_method(:run) { `echo changed` }; end", "Worker#run")
    assert_equal "UNKNOWN", result.fetch("status")
    assert_includes result.fetch("unresolved_calls").map { |call| call.fetch("reason") }, "dynamic class-level method change"
  end

  def test_attribute_index_and_constant_mutations_are_unknown
    source = <<~RUBY
      class Worker
        def run(object, values)
          object.value += 1
          values[0] ||= 1
        end
        VALUE = 2
      end
    RUBY
    result = analyze(source, "Worker#run")
    assert_equal "UNKNOWN", result.fetch("status")
    reasons = result.fetch("unresolved_calls").map { |call| call.fetch("reason") }
    assert_includes reasons, "attribute or index mutation is unresolved"
    assert_includes reasons, "class-level constant mutation is unresolved"
  end

  def test_invalid_revoked_flag_does_not_validate_contract
    empty = { needs: [], reads: [], writes: [], fails: [] }
    result = RubyVow::Analysis::SourceEffects.analyze(
      "class Worker; def run; Ledger.write; end; end", target: "Worker#run", declared_effects: {},
      external_effects: { "Ledger.write" => { id: "ledger", effects: empty, dependencies: "bad", approved: true, revoked: "false" } }
    )
    assert_equal "UNKNOWN", result.fetch("status")
    assert_match(/invalid revoked flag/, result.dig("contract_errors", 0, "reason"))
  end

  def test_explicit_false_or_nil_effect_array_is_invalid
    source = "class Worker; def run; Ledger.write; end; end"
    [false, nil].each do |value|
      result = RubyVow::Analysis::SourceEffects.analyze(
        source, target: "Worker#run", declared_effects: {},
        external_effects: { "Ledger.write" => { needs: [], reads: [], writes: value, fails: [] } }
      )
      assert_equal "UNKNOWN", result.fetch("status")
      assert_match(/invalid external effect contract/, result.dig("unresolved_calls", 0, "reason"))
    end
  end

  def test_mixed_duplicate_keys_empty_names_and_invalid_unknown_flags_are_rejected
    source = "class Worker; def run; Ledger.write; end; end"
    [
      { writes: [], "writes" => [] },
      { writes: ["", "users"] },
      { writes: ["   "] },
      { writes: [], unknown: nil },
      { writes: [], unknown: true, "unknown" => false }
    ].each do |effects|
      result = RubyVow::Analysis::SourceEffects.analyze(
        source, target: "Worker#run", declared_effects: {}, external_effects: { "Ledger.write" => effects }
      )
      assert_equal "UNKNOWN", result.fetch("status")
      assert_match(/invalid external effect contract/, result.dig("unresolved_calls", 0, "reason"))
    end
  end

  def test_missing_target_remains_unknown
    result = analyze("class Worker; def other; end; end", "Worker#missing")
    assert_equal "UNKNOWN", result.fetch("status")
    assert_equal "TARGET_UNRESOLVED", result.dig("errors", 0, "code")
  end

  def test_typed_integer_arithmetic_and_comparison_are_tested_with_explicit_assumption
    source = <<~RUBY
      class Counter
        def positive?(left, right)
          (left + right * 2) - 1 > 0
        end
      end
    RUBY
    typed = { target: "Counter#positive?", params: [
      { name: "left", type: "Integer" }, { name: "right", type: "Integer" }
    ] }
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Counter#positive?", declared_effects: {}, external_effects: {}, typed_method: typed
    )
    assert_equal "TESTED", result.fetch("status")
    assert_empty result.fetch("unresolved_calls")
    assert_equal ["typed Integer parameters use standard Integer arithmetic/comparison dispatch; source contains no detected Integer operator redefinition"],
                 result.fetch("analysis_assumptions")
    assert_equal false, result.fetch("complete")
  end

  def test_untyped_reassigned_and_division_operations_remain_unknown
    typed = { target: "Counter#value", params: [{ name: "n", type: "Integer" }] }
    [
      "class Counter; def value(n); n + 1; end; end", # no type binding
      "class Counter; def value(n); n = 2; n + 1; end; end",
      "class Counter; def value(n); n, other = 1, 2; n + 1; end; end",
      "class Counter; def value(n); [1].each { |n| n + 1 }; end; end",
      "class Counter; def value(n); n / 2; end; end"
    ].each_with_index do |source, index|
      binding = index.zero? ? nil : typed
      result = RubyVow::Analysis::SourceEffects.analyze(
        source, target: "Counter#value", declared_effects: {}, external_effects: {}, typed_method: binding
      )
      assert_equal "UNKNOWN", result.fetch("status")
      assert_equal "unregistered external or unresolved dispatch", result.dig("unresolved_calls", 0, "reason")
    end
  end

  def test_integer_operator_redefinition_invalidates_typed_refinement
    source = "class Integer; def +(other); 0; end; end\nclass Counter; def value(n); n + 1; end; end"
    typed = { target: "Counter#value", params: [{ name: "n", type: "Integer" }] }
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Counter#value", declared_effects: {}, external_effects: {}, typed_method: typed
    )
    assert_equal "UNKNOWN", result.fetch("status")
    assert_equal "unregistered external or unresolved dispatch", result.dig("unresolved_calls", 0, "reason")
  end

  def test_dynamic_core_method_change_invalidates_typed_refinement
    source = "Integer.class_eval { define_method(:+) { |other| 0 } }\nclass Counter; def value(n); n + 1; end; end"
    typed = { target: "Counter#value", params: [{ name: "n", type: "Integer" }] }
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Counter#value", declared_effects: {}, external_effects: {}, typed_method: typed
    )
    assert_equal "UNKNOWN", result.fetch("status")
    assert_equal "unregistered external or unresolved dispatch", result.dig("unresolved_calls", 0, "reason")
  end
end
