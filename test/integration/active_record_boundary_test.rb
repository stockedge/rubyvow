# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "pathname"
require "rubyvow/rails/active_record"

class ActiveRecordBoundaryTest < Minitest::Test
  def test_sql_classifier_recognizes_known_and_unknown_statement_heads
    classifier = RubyVow::Rails::ActiveRecordTrace
    fixture = Pathname(__dir__).join("../fixtures/sql_effects.json")
    cases = JSON.parse(fixture.read).fetch("cases")
    cases.each do |row|
      assert_equal row.fetch("expected").to_sym, classifier.send(:classify, row.fetch("sql")), row.fetch("sql")
    end
  end
end
