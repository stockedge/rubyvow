# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow/analysis/source_effects"

class T09Test < Minitest::Test
  SOURCE = <<~RUBY
    class UserWriter
      def write(id)
        persist_user(id)
      end

      private

      def persist_user(id)
        User.update!(id)
      end
    end
  RUBY
  WRITES_USERS = { "User.update!" => { writes: ["users"] } }.freeze

  def test_private_indirect_write_is_attributed_to_public_entry
    result = RubyVow::Analysis::SourceEffects.analyze(
      SOURCE, target: "UserWriter#write", declared_effects: { writes: [] },
      external_effects: WRITES_USERS
    )
    assert_equal "REFUTED", result.fetch("status")
    assert_equal ["users"], result.dig("observed_effects", "writes")
    assert_equal ["UserWriter#write", "UserWriter#persist_user", "User.update!"],
                 result.dig("effect_chains", "writes:users")
    private_call = result.fetch("resolved_calls").find { |call| call["target"] == "UserWriter#persist_user" }
    assert_equal "private", private_call.fetch("visibility").to_s
  end

  def test_declared_effect_fits_and_unresolved_send_is_distinct_unknown
    declared = RubyVow::Analysis::SourceEffects.analyze(
      SOURCE, target: "UserWriter#write", declared_effects: { writes: ["users"] },
      external_effects: WRITES_USERS
    )
    assert_equal "TESTED", declared.fetch("status")

    source = <<~RUBY
      class DynamicWriter
        def write(record)
          self.send(:persist!, record)
        end
      end
    RUBY
    unknown = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "DynamicWriter#write", declared_effects: { writes: [] },
      external_effects: {}
    )
    assert_equal "UNKNOWN", unknown.fetch("status")
    assert_equal "dynamic dispatch", unknown.dig("unresolved_calls", 0, "reason")
    assert_equal ["DynamicWriter#write", "self.send"], unknown.dig("unresolved_calls", 0, "chain")
  end

  def test_known_violation_and_unresolved_dispatch_are_both_reported
    source = SOURCE.sub("User.update!(id)", "User.update!(id)\n        self.send(:flush)")
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "UserWriter#write", declared_effects: { writes: [] },
      external_effects: WRITES_USERS
    )
    assert_equal "REFUTED", result.fetch("status")
    assert_includes result.fetch("reason_codes"), "EFFECT_EXCESS"
    assert_includes result.fetch("reason_codes"), "UNRESOLVED_DISPATCH"
    assert_equal 1, result.fetch("unresolved_calls").length
  end

  def test_default_argument_effects_and_recursive_effect_closure_are_included
    source = <<~RUBY
      class Workflow
        def start(value = Clock.read)
          first
        end

        private

        def first
          second
        end

        def second
          Store.write
          first if false
        end
      end
    RUBY
    effects = {
      "Clock.read" => { reads: ["clock"] },
      "Store.write" => { writes: ["records"] }
    }
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Workflow#start", declared_effects: { reads: ["clock"], writes: ["records"] },
      external_effects: effects
    )
    assert_equal "TESTED", result.fetch("status")
    assert_equal ["clock"], result.dig("observed_effects", "reads")
    assert_equal ["records"], result.dig("observed_effects", "writes")
    assert_includes result.fetch("resolved_calls").map { |call| call["target"] }, "Workflow#second"
  end

  def test_rescue_suppresses_only_definitely_caught_failures_and_keeps_handler_effects
    source = <<~RUBY
      class Worker
        def execute
          perform
        rescue RuntimeError
          Store.recover
        else
          Store.complete
        ensure
          Store.cleanup
        end

        private

        def perform
          risky
        end
      end
    RUBY
    external = {
      "risky" => { fails: ["RuntimeError"] },
      "Store.recover" => { writes: ["audit"] },
      "Store.complete" => { writes: ["completed"] },
      "Store.cleanup" => { writes: ["cleanup"] }
    }
    caught = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#execute", declared_effects: { writes: ["audit", "completed", "cleanup"] }, external_effects: external
    )
    assert_equal "TESTED", caught.fetch("status")
    assert_empty caught.dig("observed_effects", "fails")
    assert_equal ["audit", "completed", "cleanup"].sort, caught.dig("observed_effects", "writes").sort

    mismatch = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#execute", declared_effects: { writes: ["audit", "completed", "cleanup"] },
      external_effects: external.merge("risky" => { fails: ["ArgumentError"] })
    )
    assert_equal "REFUTED", mismatch.fetch("status")
    assert_equal ["ArgumentError"], mismatch.dig("observed_effects", "fails")
  end

  def test_rescue_handler_rethrow_remains_unknown_and_ensure_effect_is_included
    source = <<~RUBY
      class Worker
        def execute
          risky
        rescue RuntimeError
          raise
        ensure
          Store.cleanup
        end
      end
    RUBY
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#execute", declared_effects: { writes: ["cleanup"] },
      external_effects: { "risky" => { fails: ["RuntimeError"] }, "Store.cleanup" => { writes: ["cleanup"] } }
    )
    assert_equal "UNKNOWN", result.fetch("status")
    assert_equal ["cleanup"], result.dig("observed_effects", "writes")
    assert result.fetch("unresolved_calls").any? { |call| call["call"] == "raise" }
  end

  def test_modifier_rescue_catches_standard_error_but_keeps_recovery_effect
    source = <<~RUBY
      class Worker
        def execute
          risky rescue Store.recover
        end
      end
    RUBY
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#execute", declared_effects: { writes: ["audit"] },
      external_effects: { "risky" => { fails: ["RuntimeError"] }, "Store.recover" => { writes: ["audit"] } }
    )
    assert_equal "TESTED", result.fetch("status")
    assert_empty result.dig("observed_effects", "fails")
    assert_equal ["audit"], result.dig("observed_effects", "writes")
  end

  def test_recursive_call_under_rescue_uses_a_finite_catch_context
    source = <<~RUBY
      class Worker
        def execute
          perform
        rescue RuntimeError
          Store.recover
        end

        private

        def perform
          risky
          perform if false
        end
      end
    RUBY
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#execute", declared_effects: { writes: ["audit"] },
      external_effects: { "risky" => { fails: ["RuntimeError"] }, "Store.recover" => { writes: ["audit"] } }
    )
    assert_equal "TESTED", result.fetch("status")
    assert_empty result.dig("observed_effects", "fails")
    assert_equal ["audit"], result.dig("observed_effects", "writes")
  end

  def test_different_rescue_scopes_do_not_leak_catches_between_calls
    source = <<~RUBY
      class Worker
        def execute
          begin
            first
          rescue RuntimeError
            Store.recover
          end
          begin
            second
          rescue ArgumentError
            Store.recover
          end
        end
      end
    RUBY
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#execute", declared_effects: { writes: ["audit"] },
      external_effects: {
        "first" => { fails: ["RuntimeError"] },
        "second" => { fails: ["RuntimeError"] },
        "Store.recover" => { writes: ["audit"] }
      }
    )
    assert_equal "REFUTED", result.fetch("status")
    assert_equal ["RuntimeError"], result.dig("observed_effects", "fails")
  end

  def test_qualified_exception_names_never_match_by_short_name
    source = <<~RUBY
      class Worker
        def execute
          risky
        rescue A::Error
          Store.recover
        end
      end
    RUBY
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#execute", declared_effects: { writes: ["audit"] },
      external_effects: { "risky" => { fails: ["B::Error"] }, "Store.recover" => { writes: ["audit"] } }
    )
    assert_equal "REFUTED", result.fetch("status")
    assert_equal ["B::Error"], result.dig("observed_effects", "fails")
  end

  def test_custom_exception_names_do_not_use_builtin_inheritance
    source = <<~RUBY
      class Worker
        def execute
          risky
        rescue Custom::ArgumentError
          Store.recover
        end
      end
    RUBY
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#execute", declared_effects: { writes: ["audit"] },
      external_effects: { "risky" => { fails: ["ArgumentError"] }, "Store.recover" => { writes: ["audit"] } }
    )
    assert_equal "REFUTED", result.fetch("status")
    assert_equal ["ArgumentError"], result.dig("observed_effects", "fails")
  end

  def test_shadowed_builtin_exception_constant_disables_hierarchy_suppression
    source = <<~RUBY
      class Worker
        class RuntimeError; end

        def execute
          risky
        rescue RuntimeError
          Store.recover
        end
      end
    RUBY
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#execute", declared_effects: { writes: ["audit"] },
      external_effects: { "risky" => { fails: ["ArgumentError"] }, "Store.recover" => { writes: ["audit"] } }
    )
    assert_equal "REFUTED", result.fetch("status")
    assert_equal ["ArgumentError"], result.dig("observed_effects", "fails")
  end

  def test_shadowed_relative_exception_does_not_match_absolute_builtin_name
    source = <<~RUBY
      class Worker
        class RuntimeError; end

        def execute
          risky
        rescue RuntimeError
          Store.recover
        end
      end
    RUBY
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#execute", declared_effects: { writes: ["audit"] },
      external_effects: { "risky" => { fails: ["::RuntimeError"] }, "Store.recover" => { writes: ["audit"] } }
    )
    assert_equal "REFUTED", result.fetch("status")
    assert_equal ["::RuntimeError"], result.dig("observed_effects", "fails")
  end

  def test_block_callback_effects_are_seen_but_uncontracted_iterator_stays_unknown
    source = <<~RUBY
      class Worker
        def execute
          [1].each { |item| Store.write(item) }
        end
      end
    RUBY
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "Worker#execute", declared_effects: { writes: ["records"] },
      external_effects: { "Store.write" => { writes: ["records"] } }
    )
    assert_equal "UNKNOWN", result.fetch("status")
    assert_equal ["records"], result.dig("observed_effects", "writes")
    assert result.fetch("unresolved_calls").any? { |call| call["call"] == "[1].each" }
  end
end
