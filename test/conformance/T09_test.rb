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
end
