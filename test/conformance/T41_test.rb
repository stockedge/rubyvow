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

  def test_real_operations_run_through_three_acquired_services_and_two_wrappers
    events = []
    clock_class = Class.new do
      def now = 17
    end
    store_class = Class.new do
      def initialize(writes) = (@writes = writes)
      def put(value)
        @writes << value
        true
      end
      def values = @writes.dup
    end
    store_wrapper_class = Class.new do
      def initialize(inner, events) = (@inner = inner; @events = events)
      def put(value)
        @events << "store_wrapper:#{value}"
        @inner.put(value)
      end
      def values = @inner.values
    end
    notify_class = Class.new do
      def initialize(events) = (@events = events)
      def send(value)
        @events << "notify:#{value}"
        true
      end
    end
    notify_wrapper_class = Class.new do
      def initialize(inner, events) = (@inner = inner; @events = events)
      def send(value)
        @events << "notify_wrapper:#{value}"
        @inner.send(value)
      end
    end

    writes = []
    clock_class.define_singleton_method(:acquire) { events << :acquire_clock; new }
    clock_class.define_singleton_method(:release) { |_instance| events << :release_clock }
    store_class.define_singleton_method(:acquire) { events << :acquire_store; new(writes) }
    store_class.define_singleton_method(:release) { |_instance| events << :release_store }
    store_wrapper_class.define_singleton_method(:acquire) { |inner| events << :acquire_store_log; new(inner, events) }
    store_wrapper_class.define_singleton_method(:release) { |_instance| events << :release_store_log }
    notify_class.define_singleton_method(:acquire) { events << :acquire_notify; new(events) }
    notify_class.define_singleton_method(:release) { |_instance| events << :release_notify }
    notify_wrapper_class.define_singleton_method(:acquire) { |inner| events << :acquire_notify_meter; new(inner, events) }
    notify_wrapper_class.define_singleton_method(:release) { |_instance| events << :release_notify_meter }
    definitions = [
      { name: 'App::ClockProvider', service: 'App::Clock', root: 'rails_boot', needs: [],
        provider: clock_class },
      { name: 'App::StoreProvider', service: 'App::Store', root: 'rails_boot', needs: ['App::ClockProvider'],
        provider: store_class },
      { name: 'App::StoreLog', service: 'App::Store', wrapper_for: 'App::StoreProvider', root: 'rails_boot',
        needs: ['App::StoreProvider'], provider: store_wrapper_class },
      { name: 'App::NotifyProvider', service: 'App::Notify', root: 'rails_boot', needs: ['App::StoreLog'],
        provider: notify_class },
      { name: 'App::NotifyMeter', service: 'App::Notify', wrapper_for: 'App::NotifyProvider', root: 'rails_boot',
        needs: ['App::NotifyProvider'], provider: notify_wrapper_class }
    ]

    Runtime::ResourceScope.new(definitions, allowed_roots: ['rails_boot']).run do |resources|
      assert_equal true, resources.call('App::Store', :put, 'payload')
      assert_equal true, resources.call('App::Notify', :send, 'alert')
      assert_equal ['payload'], resources.service('App::Store').values
      assert_raises(Runtime::ServiceContractError) { resources.call('App::Store', :missing_operation) }
      assert_raises(Runtime::ServiceContractError) { resources.call('App::Store', :to_s) }
    end

    assert_includes events, 'store_wrapper:payload'
    assert_includes events, 'notify_wrapper:alert'
    assert_equal [:release_notify_meter, :release_notify, :release_store_log, :release_store, :release_clock], events.last(5)
  end

  def test_failed_acquire_cleans_its_partial_state_and_releases_prior_successes
    events = []
    ready_provider = Class.new
    ready_provider.define_singleton_method(:acquire) { events << :ready_acquired; :ready }
    ready_provider.define_singleton_method(:release) { |_value| events << :ready_released; raise 'cleanup failed' }
    partial_provider = Class.new
    partial_provider.define_singleton_method(:acquire) do
      events << :partial_started
      begin
        raise 'acquire failed'
      rescue RuntimeError
        events << :partial_rolled_back
        raise
      end
    end
    partial_provider.define_singleton_method(:release) { |_value| events << :partial_released }
    definitions = [
      { name: 'App::Ready', needs: [], provider: ready_provider },
      { name: 'App::Partial', needs: ['App::Ready'], provider: partial_provider }
    ]
    scope = Runtime::ResourceScope.new(definitions)
    error = assert_raises(RuntimeError) do
      scope.run { flunk 'body must not execute after acquire failure' }
    end
    assert_equal 'acquire failed', error.message
    assert_equal [:ready_acquired, :partial_started, :partial_rolled_back, :ready_released], events
    assert_equal [{ 'name' => 'App::Ready', 'class' => 'RuntimeError', 'message' => 'cleanup failed' }],
      scope.release_errors_for(error)
  end

  def test_class_provider_requires_acquire_and_release_as_a_pair
    provider = Class.new
    provider.define_singleton_method(:acquire) { :resource }
    assert_raises(ArgumentError) do
      Runtime::ResourceScope.new([{ name: 'App::Incomplete', provider: provider }])
    end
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

  def test_service_contract_maps_to_distinct_provider_and_wrapper_names
    operation = { requires: "key != nil", ensures: "result == true", effects: {} }
    manifest = {
      services: [{ name: "App::Store", operations: { "put" => operation } }],
      providers: [
        { name: "App::SqlStore", service: "App::Store", needs: [], root: "rails_boot", effects: {},
          operations: { "put" => operation.dup } },
        { name: "App::LoggedStore", service: "App::Store", wrapper: true, wrapper_for: "App::SqlStore",
          needs: ["App::SqlStore"], root: "rails_boot", effects: {}, operations: { "put" => operation.dup } }
      ],
      scopes: [{ bindings: [{ service: "App::Store" }], allowed_roots: ["rails_boot"], declared_effects: {} }]
    }

    result = Analysis.analyze(manifest)
    assert_equal "TESTED", result.fetch("status"), result.fetch("errors").inspect
    assert_equal %w[App::SqlStore App::LoggedStore], result.fetch("provider_order")

    ambiguous = Marshal.load(Marshal.dump(manifest))
    ambiguous[:providers] << { name: "App::AuditedStore", service: "App::Store", wrapper: true,
      wrapper_for: "App::SqlStore", needs: ["App::SqlStore"], root: "rails_boot", effects: {},
      operations: { "put" => operation.dup } }
    rejected = Analysis.analyze(ambiguous)
    assert_equal "REFUTED", rejected.fetch("status")
    assert_includes rejected.fetch("errors").map { |error| error.fetch("code") }, "SERVICE_PROVIDER_MAPPING"

    dangling = Marshal.load(Marshal.dump(manifest))
    dangling[:providers][1][:wrapper_for] = "App::MissingStore"
    rejected = Analysis.analyze(dangling)
    assert_equal "REFUTED", rejected.fetch("status")
    assert_includes rejected.fetch("errors").map { |error| error.fetch("code") }, "RESOURCE_WRAPPER"

    cyclic = Marshal.load(Marshal.dump(manifest))
    cyclic[:providers] << { name: "App::CycleStore", service: "App::Store", wrapper: true,
      wrapper_for: "App::LoggedStore", needs: ["App::LoggedStore"], root: "rails_boot", effects: {},
      operations: { "put" => operation.dup } }
    cyclic[:providers][1][:wrapper_for] = "App::CycleStore"
    cyclic[:providers][1][:needs] = ["App::CycleStore"]
    rejected = Analysis.analyze(cyclic)
    assert_equal "REFUTED", rejected.fetch("status")
    assert_includes rejected.fetch("errors").map { |error| error.fetch("code") }, "PROVIDER_CYCLE"

    manifest[:providers][1][:service] = "App::OtherStore"
    rejected = Analysis.analyze(manifest)
    assert_equal "REFUTED", rejected.fetch("status")
    assert_includes rejected.fetch("errors").map { |error| error.fetch("code") }, "SERVICE_PROVIDER_MAPPING"

    manifest[:providers][1][:service] = "App::Store"
    manifest[:providers][1][:operations]["put"][:requires] = "key != nil && actor.tenant == key.tenant"
    rejected = Analysis.analyze(manifest)
    assert_equal "REFUTED", rejected.fetch("status")
    assert_includes rejected.fetch("errors").map { |error| error.fetch("code") }, "CONTRACT_REFINEMENT"
  end

  def test_transitive_authority_is_checked_and_every_acquired_provider_declares_lifecycle_effects
    manifest = {
      services: [{ name: "App::Store", operations: {
        "put" => { requires: "key != nil", ensures: "result == true", effects: {} }
      } }],
      providers: [
        { name: "App::Store", needs: ["App::Database"], root: "rails_boot", effects: {},
          acquire: true, release: true,
          acquire_effects: {}, release_effects: {},
          operations: { "put" => { requires: "key != nil", ensures: "result == true", effects: {} } } },
        { name: "App::Database", needs: [], root: "rails_boot", effects: { writes: ["records"] },
          acquire: true, release: true, operations: {} }
      ],
      scopes: [{ bindings: [{ service: "App::Store" }], allowed_roots: ["rails_boot"],
                 declared_effects: { writes: ["records"] } }]
    }
    result = Analysis.analyze(manifest)
    assert_equal "UNKNOWN", result.fetch("status")
    assert_includes result.fetch("errors").map { |error| error.fetch("code") }, "RESOURCE_EFFECT_UNKNOWN"

    manifest[:providers][1][:acquire_effects] = {}
    manifest[:providers][1][:release_effects] = {}
    result = Analysis.analyze(manifest)
    assert_equal "TESTED", result.fetch("status")

    manifest[:providers][1][:root] = "raw_socket"
    result = Analysis.analyze(manifest)
    assert_equal "REFUTED", result.fetch("status")
    assert_includes result.fetch("errors").map { |error| error.fetch("code") }, "PROVIDE_ROOT"

    manifest[:providers][1][:effects] = {}
    manifest[:providers][1][:acquire_effects] = { writes: ["records"] }
    result = Analysis.analyze(manifest)
    assert_equal "REFUTED", result.fetch("status")
    assert_includes result.fetch("errors").map { |error| error.fetch("code") }, "PROVIDE_ROOT",
      "lifecycle-only IO effects still require an allowed authority root"

    manifest[:providers][1][:root] = nil
    manifest[:providers][1][:effects] = {}
    manifest[:providers][1][:acquire_effects] = {}
    manifest[:scopes][0][:declared_effects] = {}
    assert_equal "TESTED", Analysis.analyze(manifest).fetch("status"), "pure dependencies do not require authority roots"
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
