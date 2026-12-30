# frozen_string_literal: true

require "minitest/autorun"
require "pathname"
require "tmpdir"
require "fileutils"
require "open3"

class RV29ServiceLayersRailsTest < Minitest::Test
  ROOT = Pathname(__dir__).join("../..").realpath
  FIXTURE = ROOT.join("test/fixtures/t12_rails_policy")
  HARNESS = <<~'RUBY'
    app_root = ARGV.fetch(0)
    ENV["RAILS_ENV"] = "test"
    Dir.chdir(app_root)
    require File.join(app_root, "config/environment")
    require "rubyvow/runtime/resources"
    ActiveRecord::Schema.define do
      create_table(:service_records, force: true) { |t| t.string :value, null: false }
    end
    class ServiceRecord < ActiveRecord::Base; end

    class StoreAdapter
      def write(value) = ServiceRecord.create!(value: value)
      def values = ServiceRecord.order(:id).pluck(:value)
    end
    class LoggedStore
      def initialize(inner, events) = (@inner = inner; @events = events)
      def write(value)
        @events << "store_wrapper:#{value}"
        @inner.write(value)
      end
      def values = @inner.values
    end
    class NotifierAdapter
      def initialize(store, events) = (@store = store; @events = events)
      def deliver(value)
        @events << "notify:#{value}"
        @store.write("notice:#{value}")
      end
    end
    class MeteredNotifier
      def initialize(inner, events) = (@inner = inner; @events = events)
      def deliver(value)
        @events << "meter:#{value}"
        @inner.deliver(value)
      end
    end

    events = []
    definitions = [
      { name: "RailsApp::ClockProvider", service: "RailsApp::Clock", root: "rails_boot", needs: [],
        acquire: ->(_deps) { events << "acquire:clock"; :clock }, release: ->(_value) { events << "release:clock" } },
      { name: "RailsApp::StoreProvider", service: "RailsApp::Store", root: "rails_boot", needs: ["RailsApp::ClockProvider"],
        acquire: ->(deps) { raise "clock missing" unless deps.fetch("RailsApp::ClockProvider") == :clock; events << "acquire:store"; StoreAdapter.new },
        release: ->(_value) { events << "release:store" } },
      { name: "RailsApp::StoreLogged", service: "RailsApp::Store", root: "rails_boot", wrapper_for: "RailsApp::StoreProvider",
        needs: ["RailsApp::StoreProvider"], acquire: ->(inner, _deps) { events << "acquire:store_wrapper"; LoggedStore.new(inner, events) },
        release: ->(_value) { events << "release:store_wrapper" } },
      { name: "RailsApp::NotifierProvider", service: "RailsApp::Notifier", root: "rails_boot", needs: ["RailsApp::StoreLogged"],
        acquire: ->(deps) { events << "acquire:notifier"; NotifierAdapter.new(deps.fetch("RailsApp::StoreLogged"), events) },
        release: ->(_value) { events << "release:notifier" } },
      { name: "RailsApp::NotifierMeter", service: "RailsApp::Notifier", root: "rails_boot", wrapper_for: "RailsApp::NotifierProvider",
        needs: ["RailsApp::NotifierProvider"], acquire: ->(inner, _deps) { events << "acquire:notifier_wrapper"; MeteredNotifier.new(inner, events) },
        release: ->(_value) { events << "release:notifier_wrapper" } }
    ]
    scope = RubyVow::Runtime::ResourceScope.new(definitions, allowed_roots: ["rails_boot"])
    scope.run do |services|
      services.service("RailsApp::Store").write("stored")
      services.service("RailsApp::Notifier").deliver("sent")
      abort "actual SQL rows mismatch" unless services.service("RailsApp::Store").values == ["stored", "notice:sent"]
    end
    expected_suffix = ["release:notifier_wrapper", "release:notifier", "release:store_wrapper", "release:store", "release:clock"]
    abort "provider releases were not reverse-topological" unless events.last(5) == expected_suffix
    abort "wrappers were bypassed" unless events.include?("store_wrapper:stored") && events.include?("meter:sent")
    puts "RAILS_LAYER_ROWS=2 WRAPPERS=2 ACQUIRE_RELEASE_ORDER=PASS"
  RUBY

  def test_real_rails_sql_service_and_wrapper_chain
    ruby = ENV.fetch("RUBYVOW_RUBY")
    Dir.mktmpdir("rubyvow-t41-") do |tmp|
      app = File.join(tmp, "app")
      FileUtils.cp_r(FIXTURE, app)
      out, err, status = Open3.capture3(ruby, "-I", ROOT.join("lib").to_s, "-e", HARNESS, app)
      assert status.success?, "real Rails provider harness failed:\n#{err}\n#{out}"
      assert_match(/RAILS_LAYER_ROWS=2 WRAPPERS=2 ACQUIRE_RELEASE_ORDER=PASS/, out)
    end
  end
end
