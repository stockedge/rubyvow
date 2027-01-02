# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow/core"
require_relative "../../lib/rubyvow/frontend/source"
require_relative "../../lib/rubyvow/analysis/types"
require_relative "../../lib/rubyvow/runtime/boundary"
require_relative "../../lib/rubyvow/verification/checker"

class StringBoundaryTest < Minitest::Test
  def test_string_type_uses_the_real_runtime_class_not_an_overridable_predicate
    impostor = Object.new
    impostor.define_singleton_method(:is_a?) { |_type| true }
    refute RubyVow::Analysis::Types.value_matches?("String", impostor)
    assert RubyVow::Analysis::Types.value_matches?("String", "ordinary string")

    subclass = Class.new(String) do
      def is_a?(_type) = false
    end
    assert RubyVow::Analysis::Types.value_matches?("String", subclass.new("subclass"))
  end

  def test_string_boundary_checks_arguments_and_return_values
    monitor = RubyVow::Runtime::BoundaryMonitor.new(
      name: "StringAPI.echo", parameters: { text: "String" }, requires: [], ensures: [], return_type: "String"
    )
    assert_equal "hello", monitor.call(text: "hello") { |env| env.fetch("text") }

    impostor = Object.new
    impostor.define_singleton_method(:is_a?) { |_type| true }
    assert_raises(RubyVow::Runtime::PreconditionViolation) do
      monitor.call(text: impostor) { flunk "body must not run for a spoofed String" }
    end
    assert_raises(RubyVow::Runtime::PostconditionViolation) do
      monitor.call(text: "hello") { |_env| 12 }
    end
  end

  def test_supported_string_type_does_not_claim_string_proofs
    source = <<~RBV
      # rubyvow: 2.0
      verified def identity(value: String) -> String
        pure
        ensures result == value
        value
      end
    RBV
    parsed = RubyVow::Frontend::Source.new("string.rbv", source).parse
    assert_empty parsed.errors
    report = RubyVow::Verification::Checker.new(parsed.methods.fetch(0), "string-source", "string.rbv").run
    assert_equal ["UNKNOWN"], report.fetch(:obligations).map { |item| item.fetch(:status) }, report.inspect
    assert_includes report.fetch(:obligations).first.fetch(:reason_codes), "TYPE_BACKEND_UNSUPPORTED"
  end
end
