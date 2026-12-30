# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/runtime/tasks"
require_relative "suite_support"

class NamedConcurrencyTest < Minitest::Test
  include NamedSuiteSupport

  def test_thread_fiber_ractor_and_postgresql_lost_update_controls
    assert ENV["RUBYVOW_PG_URL"], "concurrency named suite requires the isolated PostgreSQL scratch URL"
    assert ENV["GEM_HOME"] && ENV["GEM_PATH"], "concurrency named suite requires workspace-local pg gems"
    run_conformance("T34_test.rb")
  end

  def test_external_clock_event_is_unknown_for_virtual_replay
    scheduler = RubyVow::Runtime::VirtualScheduler.new(program_digest: "named-concurrency", seed: 17)
    scheduler.schedule(time: 1, kind: "wall_clock", external: true)
    result = scheduler.run
    assert_equal "UNKNOWN", result.fetch("status")
    assert_equal true, result.fetch("external_event")
  end
end
