# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/runtime/resources"

class RuntimeResourcesTest < Minitest::Test
  def test_acquires_dependency_order_and_releases_reverse_order
    events = []
    defs = [
      { name: "Example::Store", needs: ["Example::Clock"],
        acquire: ->(deps) { events << [:acquire_store, deps.keys]; :store },
        release: ->(instance) { events << [:release_store, instance] } },
      { name: "Example::Clock", needs: [],
        acquire: ->(_deps) { events << [:acquire_clock]; :clock },
        release: ->(instance) { events << [:release_clock, instance] } }
    ]
    scope = RubyVow::Runtime::ResourceScope.new(defs)
    assert_equal :done, scope.run { |resources| assert_equal :store, resources.fetch("Example::Store"); :done }
    assert_equal [[:acquire_clock], [:acquire_store, ["Example::Clock"]],
                  [:release_store, :store], [:release_clock, :clock]], events
  end

  def test_partial_acquisition_failure_releases_only_successes_and_releases_all_after_error
    events = []
    defs = [
      { name: "Example::A", needs: [], acquire: ->(_) { events << :a; :a }, release: ->(_) { events << :ra; raise "cleanup" } },
      { name: "Example::B", needs: ["Example::A"], acquire: ->(_) { raise "acquire" }, release: ->(_) { events << :rb } }
    ]
    error = assert_raises(RuntimeError) { RubyVow::Runtime::ResourceScope.new(defs).run { flunk } }
    assert_equal "acquire", error.message
    assert_equal [:a, :ra], events
  end
end
