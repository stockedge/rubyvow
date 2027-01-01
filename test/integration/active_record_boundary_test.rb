# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "pathname"
require "rubyvow/rails/active_record"

class ActiveRecordBoundaryTest < Minitest::Test
  Bind = Struct.new(:name, :type, :database_value) do
    def value_for_database = database_value
  end

  def test_sql_classifier_recognizes_known_and_unknown_statement_heads
    classifier = RubyVow::Rails::ActiveRecordTrace
    fixture = Pathname(__dir__).join("../fixtures/sql_effects.json")
    cases = JSON.parse(fixture.read).fetch("cases")
    cases.each do |row|
      assert_equal row.fetch("expected").to_sym, classifier.send(:classify, row.fetch("sql")), row.fetch("sql")
    end
  end

  def test_bind_observation_is_typed_hashed_by_default_and_opened_only_on_request
    bind = Bind.new("tenant_id", :integer, 7)
    trace = RubyVow::Rails::ActiveRecordTrace

    safe = trace.send(:normalize_binds, [bind], include_values: false)
    assert_empty safe.fetch(:unknown)
    assert_equal "tenant_id", safe.fetch(:values).first.fetch("name")
    assert_equal "integer", safe.fetch(:values).first.fetch("type")
    refute safe.fetch(:values).first.key?("value")
    assert_match(/\A[0-9a-f]{64}\z/, safe.fetch(:values).first.fetch("value_sha256"))

    explicit = trace.send(:normalize_binds, [bind], include_values: true)
    assert_equal 7, explicit.fetch(:values).first.fetch("value")

    unknown = trace.send(:normalize_binds, [Object.new], include_values: false)
    assert_empty unknown.fetch(:values)
    assert_equal "unsupported bind object", unknown.fetch(:unknown).first.fetch("reason")
    observation = RubyVow::Rails::Observation.new
    observation.unknown_binds.concat(unknown.fetch(:unknown))
    refute observation.complete?
    assert_equal "unknown", observation.to_h.fetch("status")
  end
end
