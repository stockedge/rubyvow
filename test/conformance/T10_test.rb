# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow/runtime/services"

class T10Test < Minitest::Test
  SERVICE = "Conformance::Clock"
  OuterClock = Class.new { def self.now = :outer }
  InnerClock = Class.new { def self.now = :inner }

  def test_nested_provider_wins_and_restores_after_exception
    runtime = RubyVow::Runtime::Services
    runtime.provide(SERVICE => OuterClock) do
      assert_equal :outer, runtime.call(SERVICE, :now)
      assert_raises(RuntimeError) do
        runtime.provide(SERVICE => InnerClock) do
          assert_equal :inner, runtime.call(SERVICE, :now)
          raise "injected"
        end
      end
      assert_equal :outer, runtime.call(SERVICE, :now)
    end
    assert_raises(RubyVow::Runtime::MissingService) { runtime.resolve(SERVICE) }
  end

  def test_provider_does_not_leak_to_another_fiber_or_thread
    runtime = RubyVow::Runtime::Services
    runtime.provide(SERVICE => OuterClock) do
      fiber_error = Fiber.new do
        begin
          runtime.resolve(SERVICE)
        rescue RubyVow::Runtime::MissingService => error
          error
        end
      end.resume
      thread_error = Thread.new do
        begin
          runtime.resolve(SERVICE)
        rescue RubyVow::Runtime::MissingService => error
          error
        end
      end.value
      assert_instance_of RubyVow::Runtime::MissingService, fiber_error
      assert_instance_of RubyVow::Runtime::MissingService, thread_error
      assert_equal :outer, runtime.call(SERVICE, :now)
    end
  end

  def test_unprovided_dynamic_entry_raises_missing_service
    assert_raises(RubyVow::Runtime::MissingService) do
      RubyVow::Runtime::Services.call(SERVICE, :now)
    end
  end
end
