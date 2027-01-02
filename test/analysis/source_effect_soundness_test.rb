# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require_relative "../../lib/rubyvow/analysis/source_effects"

class SourceEffectSoundnessTest < Minitest::Test
  def pinned_contract(id, effects, target: "Ledger.write", dependencies: [], approved: true, revoked: false)
    artifact_digest = Digest::SHA256.hexdigest("artifact-for-#{id}")
    history = [{ event_id: "#{id}:approval", decision: "approved", approver: "security-team",
                 timestamp: "2026-12-30T00:00:00Z", artifact_sha256: artifact_digest }]
    if revoked
      history << { event_id: "#{id}:revocation", decision: "revoked", approver: "security-team",
                   timestamp: "2026-12-31T00:00:00Z", artifact_sha256: artifact_digest }
    end
    { id: id, target: target, effects: effects, dependencies: dependencies, approved: approved, revoked: revoked,
      package: { name: "test-gem", version: "1.0.0", platform: "ruby", artifact_path: "test-gem.gem",
                 artifact_sha256: artifact_digest },
      approval_history: history.map { |event| event.transform_keys(&:to_s) } }
  end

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

  def test_effects_inside_callbacks_are_closed_over_the_caller
    source = <<~RUBY
      class Worker
        def run
          Hooks.each { |item| Ledger.write(item) }
        end
      end
    RUBY
    empty = { needs: [], reads: [], writes: [], fails: [] }
    result = RubyVow::Analysis::SourceEffects.analyze(source, target: "Worker#run", declared_effects: {},
      external_effects: {
        "Hooks.each" => empty,
        "Ledger.write" => { needs: [], reads: [], writes: ["ledger"], fails: [] }
      })
    assert_equal "REFUTED", result.fetch("status"), result.inspect
    assert_equal ["ledger"], result.dig("observed_effects", "writes")
    assert_equal ["Worker#run", "Ledger.write"], result.dig("effect_chains", "writes:ledger")

    covered = RubyVow::Analysis::SourceEffects.analyze(source, target: "Worker#run",
      declared_effects: { writes: ["ledger"] },
      external_effects: {
        "Hooks.each" => empty,
        "Ledger.write" => { needs: [], reads: [], writes: ["ledger"], fails: [] }
      })
    assert_equal "UNKNOWN", covered.fetch("status"), covered.inspect
    assert_equal ["ledger"], covered.dig("observed_effects", "writes")
    assert_includes covered.fetch("unresolved_calls").map { |call| call.fetch("reason") },
      "callback execution timing is unresolved for an opaque callee"

    # Mutant: omitting the block's callback effect must not be accepted.
    callback_missing = RubyVow::Analysis::SourceEffects.analyze(source, target: "Worker#run",
      declared_effects: {}, external_effects: { "Hooks.each" => empty })
    assert_equal "UNKNOWN", callback_missing.fetch("status"), callback_missing.inspect
    assert_equal true, callback_missing.dig("observed_effects", "unknown")
    reasons = callback_missing.fetch("unresolved_calls").map { |call| call.fetch("reason") }
    assert_includes reasons, "unregistered external or unresolved dispatch"
    assert_includes reasons, "callback execution timing is unresolved for an opaque callee"

    rescued_callback = <<~RUBY
      class Worker
        def run
          begin
            Hooks.register { Ledger.write }
          rescue ArgumentError
            nil
          end
        end
      end
    RUBY
    callback_failure = RubyVow::Analysis::SourceEffects.analyze(rescued_callback, target: "Worker#run",
      declared_effects: { fails: ["ArgumentError"] }, external_effects: {
        "Hooks.register" => empty,
        "Ledger.write" => { needs: [], reads: [], writes: [], fails: ["ArgumentError"] }
      })
    assert_equal "UNKNOWN", callback_failure.fetch("status"), callback_failure.inspect
    assert_equal true, callback_failure.dig("observed_effects", "unknown")
    assert_equal ["ArgumentError"], callback_failure.dig("observed_effects", "fails")
    assert_includes callback_failure.fetch("unresolved_calls").map { |call| call.fetch("reason") },
      "callback execution timing is unresolved for an opaque callee"

    locally_rescued = rescued_callback.sub("Hooks.register { Ledger.write }", <<~RUBY.strip)
      Hooks.register do
        begin
          Ledger.write
        rescue ArgumentError
          Recovery.notify
        end
      end
    RUBY
    local_rescue_report = RubyVow::Analysis::SourceEffects.analyze(locally_rescued, target: "Worker#run",
      declared_effects: { reads: ["recovery"] }, external_effects: {
        "Hooks.register" => empty,
        "Ledger.write" => { needs: [], reads: [], writes: [], fails: ["ArgumentError"] },
        "Recovery.notify" => { needs: [], reads: ["recovery"], writes: [], fails: [] }
      })
    assert_equal "UNKNOWN", local_rescue_report.fetch("status"), local_rescue_report.inspect
    assert_empty local_rescue_report.dig("observed_effects", "fails")
    assert_equal ["recovery"], local_rescue_report.dig("observed_effects", "reads")
  end

  def test_rescue_scope_and_ensure_effects_are_composed_without_swallowing_handler_failures
    source = <<~RUBY
      class Worker
        def run
          begin
            Ledger.read
          rescue ArgumentError
            Recovery.notify
          ensure
            Audit.record
          end
        end
      end
    RUBY
    result = RubyVow::Analysis::SourceEffects.analyze(source, target: "Worker#run",
      declared_effects: { reads: ["recovery", "audit"], writes: ["ledger"], fails: ["RuntimeError"] },
      external_effects: {
        "Ledger.read" => { needs: [], reads: [], writes: ["ledger"], fails: ["ArgumentError"] },
        "Recovery.notify" => { needs: [], reads: ["recovery"], writes: [], fails: ["RuntimeError"] },
        "Audit.record" => { needs: [], reads: ["audit"], writes: [], fails: [] }
      })
    assert_equal "TESTED", result.fetch("status"), result.inspect
    assert_equal ["audit", "recovery"], result.dig("observed_effects", "reads").sort
    assert_equal ["ledger"], result.dig("observed_effects", "writes")
    assert_equal ["RuntimeError"], result.dig("observed_effects", "fails")
    assert_equal ["Worker#run", "Recovery.notify"], result.dig("effect_chains", "fails:RuntimeError")

    # Mutant: a rescue around the protected body does not catch a handler's failure.
    missing_handler_failure = RubyVow::Analysis::SourceEffects.analyze(source, target: "Worker#run",
      declared_effects: { reads: ["recovery", "audit"], writes: ["ledger"] },
      external_effects: {
        "Ledger.read" => { needs: [], reads: [], writes: ["ledger"], fails: ["ArgumentError"] },
        "Recovery.notify" => { needs: [], reads: ["recovery"], writes: [], fails: ["RuntimeError"] },
        "Audit.record" => { needs: [], reads: ["audit"], writes: [], fails: [] }
      })
    assert_equal "REFUTED", missing_handler_failure.fetch("status"), missing_handler_failure.inspect
    assert_includes missing_handler_failure.fetch("excess_effects"), "fails:RuntimeError"
  end

  def test_terminal_return_from_ensure_suppresses_pending_failure_effect
    source = <<~RUBY
      class Worker
        def run
          begin
            Ledger.write
          ensure
            return :overridden
          end
        end
      end
    RUBY
    result = RubyVow::Analysis::SourceEffects.analyze(source, target: "Worker#run",
      declared_effects: { writes: ["ledger"], fails: ["RuntimeError"] },
      external_effects: { "Ledger.write" => { needs: [], reads: [], writes: ["ledger"], fails: ["RuntimeError"] } })
    assert_equal "TESTED", result.fetch("status"), result.inspect
    assert_equal ["ledger"], result.dig("observed_effects", "writes")
    assert_empty result.dig("observed_effects", "fails")

    cleanup_failure = source.sub("return :overridden", "Audit.finish\n            return :overridden")
    cleanup = RubyVow::Analysis::SourceEffects.analyze(cleanup_failure, target: "Worker#run",
      declared_effects: { writes: ["ledger"], fails: ["ArgumentError"] },
      external_effects: {
        "Ledger.write" => { needs: [], reads: [], writes: ["ledger"], fails: ["RuntimeError"] },
        "Audit.finish" => { needs: [], reads: [], writes: [], fails: ["ArgumentError"] }
      })
    assert_equal "TESTED", cleanup.fetch("status"), cleanup.inspect
    assert_equal ["ArgumentError"], cleanup.dig("observed_effects", "fails")

    conditional = source.sub("return :overridden", "return :overridden if flag")
    unknown = RubyVow::Analysis::SourceEffects.analyze(conditional, target: "Worker#run",
      declared_effects: { writes: ["ledger"], fails: ["RuntimeError"] },
      external_effects: { "Ledger.write" => { needs: [], reads: [], writes: ["ledger"], fails: ["RuntimeError"] } })
    assert_equal "UNKNOWN", unknown.fetch("status"), unknown.inspect
    assert_equal "non-terminal or conditional ensure return is outside the effect model",
      unknown.dig("unresolved_calls", 0, "reason")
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
    assert_equal true, result.dig("observed_effects", "unknown")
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

  def test_rubyvow_unchecked_block_is_unknown_even_with_an_external_contract
    source = "class Worker; def run; unchecked do; External.write; 1; end; end; end"
    empty = { needs: [], reads: [], writes: [], fails: [] }
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#run", declared_effects: {},
      external_effects: { "unchecked" => empty, "External.write" => empty }, rubyvow_unchecked: true
    )
    assert_equal "UNKNOWN", result.fetch("status")
    assert_equal "unchecked block result and effects are unknown", result.dig("unresolved_calls", 0, "reason")
  end

  def test_ordinary_ruby_unchecked_call_can_use_its_explicit_contract
    source = "class Worker; def run; unchecked do; 1; end; end; end"
    empty = { needs: [], reads: [], writes: [], fails: [] }
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#run", declared_effects: {}, external_effects: { "unchecked" => empty }
    )
    assert_equal "TESTED", result.fetch("status")
  end

  def test_duplicate_contract_ids_are_rejected_even_if_one_record_is_revoked
    source = "class Worker; def run; Ledger.write; end; end"
    empty = { needs: [], reads: [], writes: [], fails: [] }
    external = {
      "Ledger.write" => pinned_contract("same-id", empty),
      "another-name" => pinned_contract("same-id", empty, revoked: true)
    }
    result = RubyVow::Analysis::SourceEffects.analyze(source, target: "Worker#run", declared_effects: {}, external_effects: external)
    assert_equal "UNKNOWN", result.fetch("status")
    assert_match(/ambiguous trusted contract id/, result.dig("contract_errors", 0, "reason"))
  end

  def test_trusted_external_contract_is_bound_to_the_exact_call_target
    source = "class Worker; def run; Ledger.write; end; end"
    effects = { needs: [], reads: [], writes: ["ledger"], fails: [] }
    exact = RubyVow::Analysis::SourceEffects.analyze(source, target: "Worker#run",
      declared_effects: { writes: ["ledger"] },
      external_effects: { "Ledger.write" => pinned_contract("ledger-write", effects) })
    assert_equal "CONDITIONAL", exact.fetch("status"), exact.inspect
    assert_equal "ledger-write", exact.dig("resolved_calls", 0, "contract_id")

    # Mutant: a fully pinned package cannot lend its effects to another method.
    wrong_target = RubyVow::Analysis::SourceEffects.analyze(source, target: "Worker#run",
      declared_effects: { writes: ["ledger"] },
      external_effects: { "Ledger.write" => pinned_contract("ledger-write", effects, target: "Other.write") })
    assert_equal "UNKNOWN", wrong_target.fetch("status"), wrong_target.inspect
    assert_match(/target mismatch/, wrong_target.dig("unresolved_calls", 0, "reason"))
    assert_match(/target mismatch/, wrong_target.dig("contract_errors", 0, "reason"))
  end

  def test_missing_dependency_id_is_not_resolved_through_external_key_alias
    source = "class Worker; def run; Ledger.write; end; end"
    empty = { needs: [], reads: [], writes: [], fails: [] }
    external = {
      "Ledger.write" => pinned_contract("root", empty, dependencies: ["hidden-key"]),
      "hidden-key" => pinned_contract("different-id", empty)
    }
    result = RubyVow::Analysis::SourceEffects.analyze(source, target: "Worker#run", declared_effects: {}, external_effects: external)
    assert_equal "UNKNOWN", result.fetch("status")
    assert_match(/missing transitive contract dependency: hidden-key/, result.dig("contract_errors", 0, "reason"))
  end

  def test_nondeterministic_effect_is_a_valid_boolean_upper_bound
    source = "class Worker; def run; Ledger.write; end; end"
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#run", declared_effects: { nondeterministic: true },
      external_effects: { "Ledger.write" => { needs: [], reads: [], writes: [], fails: [], nondeterministic: true } }
    )
    assert_equal "TESTED", result.fetch("status")
    assert_equal true, result.dig("observed_effects", "nondeterministic")
  end

  def test_invalid_nondeterministic_flags_are_rejected
    source = "class Worker; def run; Ledger.write; end; end"
    [nil, "true", 1].each do |flag|
      result = RubyVow::Analysis::SourceEffects.analyze(
        source, target: "Worker#run", declared_effects: {},
        external_effects: { "Ledger.write" => { needs: [], reads: [], writes: [], fails: [], nondeterministic: flag } }
      )
      assert_equal "UNKNOWN", result.fetch("status")
      assert_match(/invalid external effect contract/, result.dig("unresolved_calls", 0, "reason"))
    end
    [nil, "false", 0].each do |flag|
      result = RubyVow::Analysis::SourceEffects.analyze(
        "class Worker; def run; end; end", target: "Worker#run", declared_effects: { nondeterministic: flag }, external_effects: {}
      )
      assert_equal "UNKNOWN", result.fetch("status")
      assert_equal "DECLARED_EFFECTS_INVALID", result.dig("errors", 0, "code")
    end
  end

  def test_builtin_nondeterminism_has_reads_and_excess_reporting
    source = "class Worker; def run; [Time.now, rand, Kernel.rand, Random.rand]; end; end"
    result = analyze(source, "Worker#run")
    assert_equal "REFUTED", result.fetch("status")
    assert_equal ["random", "wall_time"], result.dig("observed_effects", "reads").sort
    assert_equal true, result.dig("observed_effects", "nondeterministic")
    assert_includes result.fetch("excess_effects"), "nondeterministic:true"
    assert_equal ["Worker#run", "Time.now"], result.dig("effect_chains", "reads:wall_time")
  end

  def test_nondeterminism_propagates_through_private_calls
    source = <<~RUBY
      class Worker
        def run; sample; end
        private
        def sample; Time.now; end
      end
    RUBY
    result = analyze(source, "Worker#run")
    assert_equal true, result.dig("observed_effects", "nondeterministic")
    assert_equal ["Worker#run", "Worker#sample", "Time.now"], result.dig("effect_chains", "nondeterministic:true")
  end

  def test_overridden_time_builtin_is_unknown
    source = "class Time; def self.now; 0; end; end; class Worker; def run; Time.now; end; end"
    result = analyze(source, "Worker#run")
    assert_equal "UNKNOWN", result.fetch("status")
    assert_match(/may be overridden or shadowed/, result.dig("unresolved_calls", 0, "reason"))
  end

  def test_builtin_calls_with_arguments_keep_effects_and_report_unknown
    source = "class Worker; def run; [Random.rand(-1), Time.now(in: Object.new)]; end; end"
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#run", declared_effects: { reads: ["random", "wall_time"], nondeterministic: true }, external_effects: {}
    )
    assert_equal "UNKNOWN", result.fetch("status")
    assert_equal ["random", "wall_time"], result.dig("observed_effects", "reads").sort
    assert_equal true, result.dig("observed_effects", "nondeterministic")
    assert_operator result.fetch("unresolved_calls").length, :>=, 2
    assert result.fetch("analysis_assumptions").any? { |item| item.include?("standard Time/Kernel/Random dispatch") }
  end

  def test_dynamic_dispatch_mutation_makes_builtin_resolution_unknown
    source = "Kernel.define_singleton_method(:rand) { 0 }; class Worker; def run; Kernel.rand; end; end"
    result = analyze(source, "Worker#run")
    assert_equal "UNKNOWN", result.fetch("status")
    assert_match(/may be overridden or shadowed/, result.dig("unresolved_calls", 0, "reason"))
  end

  def test_opened_builtin_module_makes_resolution_unknown
    source = "module Kernel; def rand; 0; end; end; class Worker; def run; ::Kernel.rand; end; end"
    result = analyze(source, "Worker#run")
    assert_equal "UNKNOWN", result.fetch("status")
    assert_match(/may be overridden or shadowed/, result.dig("unresolved_calls", 0, "reason"))
  end

  def test_root_qualified_standard_builtins_are_recognized
    source = "class Worker; def run; [::Time.now, ::Kernel.rand]; end; end"
    result = analyze(source, "Worker#run")
    assert_equal "REFUTED", result.fetch("status")
    assert_equal ["random", "wall_time"], result.dig("observed_effects", "reads").sort
    assert_equal true, result.dig("observed_effects", "nondeterministic")
  end

  def test_unknown_superclass_makes_implicit_rand_unknown
    source = "class A < FrameworkBase; def x; rand; end; end"
    result = analyze(source, "A#x")
    assert_equal "UNKNOWN", result.fetch("status")
    assert_match(/may be overridden or shadowed/, result.dig("unresolved_calls", 0, "reason"))
  end

  def test_root_qualified_time_survives_unknown_superclass
    source = "class A < FrameworkBase; def x; ::Time.now; end; end"
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "A#x", declared_effects: { reads: ["wall_time"], nondeterministic: true }, external_effects: {}
    )
    assert_equal "TESTED", result.fetch("status")
    assert_equal ["wall_time"], result.dig("observed_effects", "reads")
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
      external_effects: { "Ledger.write" => { id: "ledger", target: "Ledger.write", effects: empty,
        dependencies: "bad", approved: true, revoked: "false" } }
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
