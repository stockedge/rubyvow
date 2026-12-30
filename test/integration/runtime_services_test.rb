# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/runtime/services"

class RuntimeServicesTest < Minitest::Test
  Clock = Class.new do
    def self.now = :outer
  end
  FixedClock = Class.new do
    def self.now = :fixed
  end

  def test_nested_provider_wins_and_outer_binding_is_restored
    RubyVow::Runtime::Services.provide("Example::Clock" => Clock) do
      assert_equal :outer, RubyVow::Runtime::Services.call("Example::Clock", :now)
      RubyVow::Runtime::Services.provide("Example::Clock" => FixedClock) do
        assert_equal :fixed, RubyVow::Runtime::Services.call("Example::Clock", :now)
      end
      assert_equal :outer, RubyVow::Runtime::Services.call("Example::Clock", :now)
    end
    assert_raises(RubyVow::Runtime::MissingService) do
      RubyVow::Runtime::Services.resolve("Example::Clock")
    end
  end

  def test_exception_restores_provider_and_fibers_do_not_inherit_it
    assert_raises(RuntimeError) do
      RubyVow::Runtime::Services.provide("Example::Clock" => FixedClock) do
        Fiber.new do
          assert_raises(RubyVow::Runtime::MissingService) do
            RubyVow::Runtime::Services.resolve("Example::Clock")
          end
        end.resume
        raise "stop"
      end
    end
    assert_raises(RubyVow::Runtime::MissingService) do
      RubyVow::Runtime::Services.resolve("Example::Clock")
    end
  end
end
