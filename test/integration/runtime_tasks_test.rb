# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/runtime/tasks"

class RuntimeTasksTest < Minitest::Test
  def test_scope_joins_tasks_and_await_is_single_use
    task = nil
    value = RubyVow::Runtime.scope(limit: 1) do |scope|
      task = scope.fork { |_token| :child }
      assert_equal :child, scope.await(task)
      :parent
    end
    assert_equal :parent, value
    assert_raises(RubyVow::Runtime::TaskAlreadyAwaited) { task.await }
  end

  def test_unawaited_child_failure_propagates_after_join
    error = assert_raises(RuntimeError) do
      RubyVow::Runtime.scope(limit: 2) do |scope|
        scope.fork { |_token| raise "child failed" }
        :parent
      end
    end
    assert_equal "child failed", error.message
  end
end
