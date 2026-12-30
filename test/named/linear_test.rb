# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/analysis/services"
require_relative "suite_support"

class NamedLinearTest < Minitest::Test
  include NamedSuiteSupport

  def test_resource_consumption_and_defer_on_all_structured_exits
    run_conformance("T42_test.rb")
  end

  def test_double_release_has_a_concrete_linear_resource_counterexample
    result = RubyVow::Analysis::Services.analyze(resource_paths: [{ outcome: "normal", events: [
      { op: "acquire", name: "socket" }, { op: "release", name: "socket" },
      { op: "release", name: "socket" }, { op: "scope_exit" }
    ] }])
    assert_equal "REFUTED", result.fetch("status")
    assert_includes result.fetch("errors").map { |item| item.fetch("code") }, "RESOURCE_DOUBLE_CONSUME"
  end
end
