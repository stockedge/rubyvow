# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/rails/active_record"
require_relative "suite_support"

class NamedTransactionsTest < Minitest::Test
  include NamedSuiteSupport

  def test_real_adapter_commit_rollback_and_external_io_history
    assert ENV["RUBYVOW_PG_URL"], "transactions named suite requires the isolated PostgreSQL scratch URL"
    assert ENV["GEM_HOME"] && ENV["GEM_PATH"], "transactions named suite requires workspace-local pg gems"
    run_conformance("T31_test.rb")
  end

  def test_unclassified_sql_prevents_complete_effect_observation
    observation = RubyVow::Rails::Observation.new
    observation.unknown_sql << "PRAGMA foreign_keys"
    refute observation.complete?
    assert_equal "unknown", observation.to_h.fetch("status")
    assert_equal ["PRAGMA foreign_keys"], observation.to_h.fetch("unknown_sql")
  end
end
