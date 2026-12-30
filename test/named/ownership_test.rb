# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/analysis/ownership"
require_relative "suite_support"

class NamedOwnershipTest < Minitest::Test
  include NamedSuiteSupport

  def test_move_loans_aliases_and_exceptional_scope_cleanup
    run_conformance("T29_test.rb")
  end

  def test_use_after_move_is_a_concrete_ownership_counterexample
    report = RubyVow::Analysis::Ownership.analyze("events" => [
      { "op" => "construct", "name" => "owned", "value" => { "count" => 1 } },
      { "op" => "move", "from" => "owned", "to" => "transferred" },
      { "op" => "read", "name" => "owned" }, { "op" => "drop", "name" => "transferred" }
    ])
    assert_equal "REFUTED", report.fetch("status")
    assert_includes report.fetch("errors").map { |item| item.fetch("code") }, "USE_AFTER_MOVE_OR_SCOPE"
  end
end
