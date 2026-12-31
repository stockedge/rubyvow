# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "pathname"
require "rubyvow/runtime/resources"
require "rubyvow/analysis/services"

class T41ServiceLayersTest < Minitest::Test
  Runtime = RubyVow::Runtime
  Analysis = RubyVow::Analysis::Services
  ROOT = Pathname(__dir__).join("../..").realpath

  def test_three_services_two_wrappers_acquire_once_and_release_in_reverse_order
    events = []
    definitions = [
      { name: "App::ClockProvider", service: "App::Clock", root: "rails_boot", needs: [],
        acquire: ->(_deps) { events << "acquire:clock"; :clock },
        release: ->(value) { events << "release:clock:#{value}" } },
      { name: "App::StoreProvider", service: "App::Store", root: "rails_boot", needs: ["App::ClockProvider"],
        acquire: ->(deps) { events << "acquire:store:#{deps.fetch('App::ClockProvider')}"; :store },
        release: ->(value) { events << "release:store:#{value}" } },
      { name: "App::StoreLog", service: "App::Store", wrapper_for: "App::StoreProvider", root: "rails_boot",
        needs: ["App::StoreProvider"],
        acquire: ->(inner, _deps) { events << "wrap:store"; [:logged, inner] },
        release: ->(value) { events << "release:store_log:#{value.fetch(0)}" } },
      { name: "App::NotifyProvider", service: "App::Notify", root: "rails_boot", needs: ["App::StoreLog"],
        acquire: ->(deps) { events << "acquire:notify:#{deps.fetch('App::StoreLog').fetch(0)}"; :notify },
        release: ->(value) { events << "release:notify:#{value}" } },
      { name: "App::NotifyMeter", service: "App::Notify", wrapper_for: "App::NotifyProvider", root: "rails_boot",
        needs: ["App::NotifyProvider"],
        acquire: ->(inner, _deps) { events << "wrap:notify"; [:metered, inner] },
        release: ->(value) { events << "release:notify_meter:#{value.fetch(0)}" } }
    ]
    scope = Runtime::ResourceScope.new(definitions, allowed_roots: ["rails_boot"])
    result = scope.run do |resources|
      assert_equal [:logged, :store], resources.service("App::Store")
      assert_equal [:metered, :notify], resources.service("App::Notify")
      assert_equal :clock, resources.service("App::Clock")
      :result
    end
    assert_equal :result, result
    assert_equal ["acquire:clock", "acquire:store:clock", "wrap:store", "acquire:notify:logged",
                  "wrap:notify", "release:notify_meter:metered", "release:notify:notify",
                  "release:store_log:logged", "release:store:store", "release:clock:clock"], events
  end

  def test_duplicate_provider_cycles_new_authority_and_partial_acquire_failure_are_rejected
    base = ->(name, needs = []) do
      { name: name, needs: needs, acquire: ->(_deps) { name }, release: ->(_value) {} }
    end
    assert_raises(ArgumentError) do
      Runtime::ResourceScope.new([base.call("App::One"), base.call("App::Two")].map { |item| item.merge(service: "App::Store") })
    end
    assert_raises(ArgumentError) do
      Runtime::ResourceScope.new([base.call("App::A", ["App::B"]), base.call("App::B", ["App::A"])])
    end
    assert_raises(ArgumentError) do
      Runtime::ResourceScope.new([base.call("App::External").merge(root: "raw_socket")], allowed_roots: ["rails_boot"])
    end

    events = []
    defs = [
      { name: "App::First", needs: [], acquire: ->(_deps) { events << :first; :first },
        release: ->(_value) { events << :release_first } },
      { name: "App::Second", needs: ["App::First"], acquire: ->(_deps) { events << :second; raise "acquire failed" },
        release: ->(_value) { events << :release_second } }
    ]
    error = assert_raises(RuntimeError) { Runtime::ResourceScope.new(defs).run { flunk "body should not run" } }
    assert_equal "acquire failed", error.message
    assert_equal [:first, :second, :release_first], events

    wrapper_events = []
    wrapped_defs = [
      { name: "App::ClientProvider", service: "App::Client", needs: [],
        acquire: ->(_) { wrapper_events << :acquire_base; :base },
        release: ->(_) { wrapper_events << :release_base } },
      { name: "App::ClientLog", service: "App::Client", wrapper_for: "App::ClientProvider",
        needs: ["App::ClientProvider"],
        acquire: ->(_, _) { wrapper_events << :acquire_wrapper; raise "wrapper setup failed" },
        release: ->(_) { wrapper_events << :release_wrapper } }
    ]
    wrapper_error = assert_raises(RuntimeError) do
      Runtime::ResourceScope.new(wrapped_defs).run { flunk "wrapper failure should bypass body" }
    end
    assert_equal "wrapper setup failed", wrapper_error.message
    assert_equal [:acquire_base, :acquire_wrapper, :release_base], wrapper_events
  end

  def test_precondition_strengthening_is_refuted_and_weaker_requirement_is_accepted
    manifest = {
      services: [{ name: "App::Store", operations: {
        "put" => { requires: "key != nil", ensures: "result == true", effects: {} }
      } }],
      providers: [{ name: "App::Store", needs: [], root: "rails_boot", effects: {}, operations: {
        "put" => { requires: "key != nil && actor.tenant == key.tenant", ensures: "result == true", effects: {} }
      } }]
    }
    result = Analysis.analyze(manifest)
    assert_equal "REFUTED", result.fetch("status")
    assert_includes result.fetch("errors").map { |error| error.fetch("code") }, "CONTRACT_REFINEMENT"

    manifest[:providers][0][:operations]["put"][:requires] = "key != nil"
    assert_equal "TESTED", Analysis.analyze(manifest).fetch("status")

    manifest[:providers][0][:operations]["put"][:ensures] = "result == true && record.persisted"
    assert_equal "TESTED", Analysis.analyze(manifest).fetch("status"), "stronger implementation guarantee is allowed"
    manifest[:services][0][:operations]["put"][:ensures] = "result == true && record.persisted"
    manifest[:providers][0][:operations]["put"][:ensures] = "result == true"
    assert_equal "REFUTED", Analysis.analyze(manifest).fetch("status"), "weaker implementation guarantee is rejected"
  end

  def test_real_rails_database_runs_through_three_services_and_two_wrappers
    ruby = ENV["RUBYVOW_RUBY"]
    assert ruby && File.file?(ruby), "T41 requires RUBYVOW_RUBY for its real Rails service fixture"
    suite = ROOT.join("test/integration/rv29_service_layers_rails_test.rb")
    out, err, status = Open3.capture3(ruby, "-I", ROOT.join("lib").to_s, suite.to_s)
    assert status.success?, "#{suite} failed:\n#{err}\n#{out}"
    assert_match(/1 runs, \d+ assertions, 0 failures, 0 errors, 0 skips/, out)
  end
end
