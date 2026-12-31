# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "json"
require "pathname"
require "tmpdir"
require "fileutils"
require_relative "support/rv20_order_source"

class RV20QuintRailsIntegrationTest < Minitest::Test
  ROOT = Pathname(__dir__).join("../..").realpath
  FIXTURE = ROOT.join("test/fixtures/t12_rails_policy")
  FLOW_SOURCE = ROOT.join("test/conformance/fixtures/T32_order_flow.rb")

  HARNESS = <<~'RUBY'
    app_root = ARGV.fetch(0)
    ENV["RAILS_ENV"] = "test"
    Dir.chdir(app_root)
    require File.join(app_root, "config/environment")
    require "rubyvow"
    require File.join(app_root, "app/models/order_flow")
    expected_gem = ENV["RUBYVOW_EXPECTED_GEM_ROOT"]
    expected_root = File.realpath(expected_gem || ENV.fetch("RUBYVOW_SOURCE_LIB"))
    rubyvow_features = $LOADED_FEATURES.select { |path| path.include?("/rubyvow/") || path.include?("\\rubyvow\\") }.map { |path| File.realpath(path) }
    abort "RubyVow feature escaped installed gem: #{rubyvow_features.inspect}" if
      rubyvow_features.empty? || rubyvow_features.any? { |path| !path.start_with?(expected_root + File::SEPARATOR) }
    label = expected_gem ? "GEM_ROOT=#{expected_root}" : "SOURCE_LIB=#{expected_root}"
    puts "RUBYVOW_LOAD_AUDIT=PASS #{label} FEATURES=#{rubyvow_features.length}"
    ActiveRecord::Schema.define do
      create_table(:orders, force: true) do |t|
        t.string :status, null: false
        t.boolean :ever_paid, null: false, default: false
        t.timestamps
      end
    end
    class Order < ActiveRecord::Base
      def apply_event(event)
        next_status, next_paid = OrderFlow.apply(status, ever_paid, event)
        return false if [next_status, next_paid] == [status, ever_paid]
        update!(status: next_status, ever_paid: next_paid)
        true
      end
    end

    states = %w[pending paid shipped cancelled]
    operations = %w[pay ship cancel]
    observed = {}
    states.product(operations).each do |state, operation|
      order = Order.create!(status: state, ever_paid: %w[paid shipped].include?(state))
      before = order.status
      before_paid = order.ever_paid
      accepted = order.apply_event(operation)
      order.reload
      expected = OrderFlow::TRANSITIONS[[state, operation]]
      abort "Rails transition mismatch #{state}/#{operation}: #{before} -> #{order.status}" unless
        accepted == !expected.nil? && order.status == (expected ? expected[0] : before) &&
        order.ever_paid == (expected ? expected[1] : before_paid)
      observed["#{state}/#{operation}"] = { "accepted" => accepted, "status" => order.status, "ever_paid" => order.ever_paid }
    end
    if (probe = ENV["RUBYVOW_MUTANT_PROBE"])
      order = Order.create!(status: "pending", ever_paid: false)
      trace = []
      if probe == "cancel_then_ship"
        trace << order.apply_event("cancel")
        order.reload
      end
      trace << order.apply_event("ship")
      order.reload
      abort "mutant probe did not reach the invalid shipping state" unless
        trace.all? && order.status == "shipped" && !order.ever_paid
      puts "RAILS_MUTANT=#{probe} TRACE=#{trace.length} INVARIANT=VIOLATED"
      exit 0
    end
    puts "RAILS_RESULTS=#{JSON.generate(observed)}"
  RUBY

  def test_quint_and_real_rails_cover_all_state_operation_pairs_and_separate_mutants
    ruby = ENV["RUBYVOW_RUBY"]
    skip "set RUBYVOW_RUBY to isolated Ruby with Rails/sqlite3" unless ruby && File.file?(ruby)
    quint = ENV["RUBYVOW_QUINT"]
    skip "set RUBYVOW_QUINT to the installed Quint CLI" unless quint && File.file?(quint)
    version_out, version_err, version_status = Open3.capture3(quint, "--version")
    assert version_status.success?, "Quint --version failed: #{version_err}"
    quint_version = version_out.strip
    assert_match(/\A\d+\.\d+\.\d+\z/, quint_version)

    Dir.mktmpdir("rubyvow-t32-") do |tmp|
      app = File.join(tmp, "app")
      FileUtils.cp_r(FIXTURE, app)
      FileUtils.cp(FLOW_SOURCE, File.join(app, "app", "models", "order_flow.rb"))
      machine = RV20OrderSource.load(FLOW_SOURCE)
      ruby_args = [ruby]
      child_env = {}
      unless ENV["RUBYVOW_EXPECTED_GEM_ROOT"]
        source_lib = ROOT.join("lib").realpath.to_s
        child_env["RUBYVOW_SOURCE_LIB"] = source_lib
        ruby_args.concat(["-I", source_lib])
      end
      rails_out, rails_err, rails_status = Open3.capture3(child_env, *ruby_args, "-e", HARNESS, app)
      assert rails_status.success?, "real Rails state grid failed:\n#{rails_err}\n#{rails_out}"
      rails_json = rails_out[/RAILS_RESULTS=(\{.*\})/, 1]
      assert rails_json, "Rails harness omitted its state grid: #{rails_out}"
      rails_results = JSON.parse(rails_json)
      assert_equal 12, rails_results.length

      states = %w[pending paid shipped cancelled]
      operations = %w[pay ship cancel]
      assert_equal machine.fetch("states"), states
      assert_equal machine.fetch("operations"), operations
      compared = 0
      compared_pairs = []
      states.product(operations).each_with_index do |(state, operation), index|
        model_path = File.join(tmp, "grid_#{index}.qnt")
        File.write(model_path, RV20OrderSource.quint_case(machine, initial_state: state, operation: operation))
        if index.zero?
          type_out, type_err, type_status = Open3.capture3(quint, "typecheck", model_path)
          assert type_status.success?, "Quint typecheck failed:\n#{type_err}\n#{type_out}"
        end
        run_out, run_err, run_status = Open3.capture3(quint, "run", model_path, "--max-steps", "1", "--seed", "11")
        assert run_status.success?, "Quint #{state}/#{operation} simulation failed:\n#{run_err}\n#{run_out}"
        states_seen = run_out.scan(/\[State \d+\] \{ order: \{ everPaid: (true|false), status: (Pending|Paid|Shipped|Cancelled) \} \}/)
        assert_equal 2, states_seen.length, "Quint omitted the initial/result state for #{state}/#{operation}: #{run_out}"
        quint_status = states_seen.last[1].downcase
        quint_paid = states_seen.last[0] == "true"
        quint_accepted = states_seen.first != states_seen.last
        rails_result = rails_results.fetch("#{state}/#{operation}")
        assert_equal rails_result.fetch("status"), quint_status,
                     "Quint/Rails status mismatch for #{state}/#{operation}"
        assert_equal rails_result.fetch("ever_paid"), quint_paid, "Quint/Rails payment history mismatch for #{state}/#{operation}"
        assert_equal rails_result.fetch("accepted"), quint_accepted,
                     "Quint/Rails acceptance mismatch for #{state}/#{operation}"
        compared += 1
        compared_pairs << "#{state}/#{operation}"
      end

      mutants = {
        "unpaid_ship" => { "source" => RV20OrderSource.inject_transition(machine.fetch("source"),
          '["pending", "ship"] => ["shipped", false]'), "operations" => ["ship"], "shortest" => 1 },
        "cancel_then_ship" => { "source" => RV20OrderSource.inject_transition(machine.fetch("source"),
          '["cancelled", "ship"] => ["shipped", false]'), "operations" => %w[cancel ship], "shortest" => 2 }
      }
      mutants.each do |name, spec|
        mutant = RV20OrderSource.load_string(spec.fetch("source"))
        mutant_app = File.join(tmp, "rails-#{name}")
        FileUtils.cp_r(FIXTURE, mutant_app)
        File.write(File.join(mutant_app, "app", "models", "order_flow.rb"), spec.fetch("source"))
        probe_env = child_env.merge("RUBYVOW_MUTANT_PROBE" => name)
        rails_mutant_out, rails_mutant_err, rails_mutant_status = Open3.capture3(probe_env,
          *ruby_args, "-e", HARNESS, mutant_app)
        assert rails_mutant_status.success?, "Rails #{name} mutant probe failed:\n#{rails_mutant_err}\n#{rails_mutant_out}"
        assert_includes rails_mutant_out, "RAILS_MUTANT=#{name}"
        assert_includes rails_mutant_out, "INVARIANT=VIOLATED"
        mutant_path = File.join(tmp, "#{name}.qnt")
        model_source = spec.fetch("operations").length == 1 ?
          RV20OrderSource.quint_case(mutant, initial_state: "pending", operation: "ship") :
          RV20OrderSource.quint_sequence(mutant, initial_state: "pending", operations: spec.fetch("operations"))
        File.write(mutant_path, model_source)
        first, first_err, first_status = Open3.capture3(quint, "run", mutant_path, "--invariant", "shipping_requires_payment", "--max-steps", "4", "--seed", "11")
        replay, replay_err, replay_status = Open3.capture3(quint, "run", mutant_path, "--invariant", "shipping_requires_payment", "--max-steps", "4", "--seed", "11")
        refute first_status.success?, "#{name} mutant unexpectedly passed Quint invariant"
        refute replay_status.success?, "#{name} replay unexpectedly passed Quint invariant"
        assert_match(/Invariant violated/, first + first_err)
        assert_match(/Invariant violated/, replay + replay_err)
        trace = first[/An example execution:.*?\[violation\]/m]
        replay_trace = replay[/An example execution:.*?\[violation\]/m]
        refute_nil trace, "#{name} omitted its Quint counterexample trace"
        assert_equal trace, replay_trace, "#{name} counterexample replay changed"
        assert_equal spec.fetch("shortest") + 1, first.scan(/\[State \d+\]/).length, "#{name} counterexample was not shortest in its deterministic model"
      end
      assert_equal 12, compared
      puts "QUINT=#{quint_version} GRID=#{compared} COUNTEREXAMPLES=REPLAYED SHORTEST=1,2 CASES=#{compared_pairs.join(',')}"
    end
  end
end
