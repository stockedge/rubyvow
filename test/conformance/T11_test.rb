# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "pathname"
require_relative "../../lib/rubyvow/ir/expression"

class T11Test < Minitest::Test
  def test_production_policy_ir_matches_all_eight_independent_truth_table_rows
    fixture_path = Pathname(__dir__).join("../fixtures/document_policy_conformance.json")
    fixture = JSON.parse(fixture_path.read)
    policy = RubyVow::IR::Expression.new(fixture.fetch("policy_ir"))
    rows = fixture.fetch("truth_table")
    observed = rows.filter_map do |row|
      actual = policy.evaluate(row.slice("same_tenant", "admin", "owner"))
      assert_equal row.fetch("allowed"), actual, row.inspect
      [row.fetch("same_tenant"), row.fetch("admin"), row.fetch("owner")] if actual
    end
    assert_equal [
      [true, false, true], [true, true, false], [true, true, true]
    ], observed
    assert_equal 8, rows.length
    assert_equal 3, observed.length
  end
end
