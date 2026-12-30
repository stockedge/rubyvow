# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/runtime/tasks"
require_relative "suite_support"

class NamedTasksTest < Minitest::Test
  include NamedSuiteSupport

  def test_task_cancellation_join_await_and_virtual_replay
    run_conformance("T44_test.rb")
  end

  def test_cancellation_is_cooperative_and_observed_only_at_check_points
    token = RubyVow::Runtime::CancellationToken.new
    token.cancel!
    assert token.cancelled?
    assert_raises(RubyVow::Runtime::TaskScopeError) { token.check! }
  end
end
