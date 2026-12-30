# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "json"
require "pathname"
require "tmpdir"
require "fileutils"

class RV20QuintRailsIntegrationTest < Minitest::Test
  ROOT = Pathname(__dir__).join("../..").realpath
  FIXTURE = ROOT.join("test/fixtures/t12_rails_policy")

  HARNESS = <<~'RUBY'
    app_root = ARGV.fetch(0)
    ENV["RAILS_ENV"] = "test"
    Dir.chdir(app_root)
    require File.join(app_root, "config/environment")
    require "rubyvow"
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
        t.timestamps
      end
    end
    class Order < ActiveRecord::Base
      TRANSITIONS = {
        ["pending", "pay"] => "paid",
        ["paid", "ship"] => "shipped",
        ["pending", "cancel"] => "cancelled",
        ["paid", "cancel"] => "cancelled"
      }.freeze

      def apply_event(event)
        target = TRANSITIONS[[status, event]]
        return false unless target
        update!(status: target)
        true
      end
    end

    states = %w[pending paid shipped cancelled]
    operations = %w[pay ship cancel]
    observed = {}
    states.product(operations).each do |state, operation|
      order = Order.create!(status: state)
      before = order.status
      accepted = order.apply_event(operation)
      order.reload
      expected = {
        ["pending", "pay"] => "paid", ["paid", "ship"] => "shipped",
        ["pending", "cancel"] => "cancelled", ["paid", "cancel"] => "cancelled"
      }[[state, operation]]
      abort "Rails transition mismatch #{state}/#{operation}: #{before} -> #{order.status}" unless
        accepted == !expected.nil? && order.status == (expected || before)
      observed["#{state}/#{operation}"] = { "accepted" => accepted, "status" => order.status }
    end

    # Each injected defect changes only the implementation path. The expected
    # transition relation above remains the independent oracle.
    unpaid = Order.create!(status: "pending")
    unpaid.update!(status: "shipped") # mutant: ship bypasses payment guard
    abort "unpaid shipping mutant was not caught" unless unpaid.reload.status == "shipped" &&
      Order::TRANSITIONS[["pending", "ship"]].nil?
    cancelled = Order.create!(status: "cancelled")
    cancelled.update!(status: "shipped") # mutant: ship after cancel
    abort "cancelled shipping mutant was not caught" unless cancelled.reload.status == "shipped" &&
      Order::TRANSITIONS[["cancelled", "ship"]].nil?
    puts "RAILS_RESULTS=#{JSON.generate(observed)}"
  RUBY

  def case_model(input, operation)
    status = input.capitalize
    ever_paid = %w[paid shipped].include?(input)
    transition = case operation
                 when "pay"
                   "if (order.status == Pending) { status: Paid, everPaid: true } else order"
                 when "ship"
                   "if (order.status == Paid) { status: Shipped, everPaid: true } else order"
                 when "cancel"
                   "if (order.status == Pending or order.status == Paid) { status: Cancelled, everPaid: order.everPaid } else order"
                 end
    <<~QNT
      module order_flow {
        type Status = Pending | Paid | Shipped | Cancelled
        type Order = { status: Status, everPaid: bool }
        var order: Order
        action init = { order' = { status: #{status}, everPaid: #{ever_paid} } }
        action step = { order' = #{transition} }
        val shipping_requires_payment = order.status != Shipped or order.everPaid
      }
    QNT
  end

  def mutant_model(name)
    init_state, init_paid, step, shortest = case name
      when "unpaid_ship"
        ["Pending", "false", "{ status: Shipped, everPaid: false }", 1]
      when "cancel_then_ship"
        ["Pending", "false", "if (order.status == Pending) { status: Cancelled, everPaid: false } else if (order.status == Cancelled) { status: Shipped, everPaid: false } else order", 2]
      end
    source = <<~QNT
      module order_flow {
        type Status = Pending | Paid | Shipped | Cancelled
        type Order = { status: Status, everPaid: bool }
        var order: Order
        action init = { order' = { status: #{init_state}, everPaid: #{init_paid} } }
        action step = { order' = #{step} }
        val shipping_requires_payment = order.status != Shipped or order.everPaid
      }
    QNT
    [source, shortest]
  end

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
      compared = 0
      compared_pairs = []
      states.product(operations).each_with_index do |(state, operation), index|
        model_path = File.join(tmp, "grid_#{index}.qnt")
        File.write(model_path, case_model(state, operation))
        if index.zero?
          type_out, type_err, type_status = Open3.capture3(quint, "typecheck", model_path)
          assert type_status.success?, "Quint typecheck failed:\n#{type_err}\n#{type_out}"
        end
        run_out, run_err, run_status = Open3.capture3(quint, "run", model_path, "--max-steps", "1", "--seed", "11")
        assert run_status.success?, "Quint #{state}/#{operation} simulation failed:\n#{run_err}\n#{run_out}"
        statuses = run_out.scan(/\[State \d+\] \{ order: \{ everPaid: (?:true|false), status: (Pending|Paid|Shipped|Cancelled) \} \}/).flatten
        assert_equal 2, statuses.length, "Quint omitted the initial/result state for #{state}/#{operation}: #{run_out}"
        quint_status = statuses.last.downcase
        quint_accepted = statuses.first.downcase != quint_status
        assert_equal rails_results.fetch("#{state}/#{operation}").fetch("status"), quint_status,
                     "Quint/Rails status mismatch for #{state}/#{operation}"
        assert_equal rails_results.fetch("#{state}/#{operation}").fetch("accepted"), quint_accepted,
                     "Quint/Rails acceptance mismatch for #{state}/#{operation}"
        compared += 1
        compared_pairs << "#{state}/#{operation}"
      end

      { "unpaid_ship" => 1, "cancel_then_ship" => 2 }.each do |name, shortest|
        mutant_path = File.join(tmp, "#{name}.qnt")
        mutant_source, model_shortest = mutant_model(name)
        assert_equal shortest, model_shortest
        File.write(mutant_path, mutant_source)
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
        assert_equal shortest + 1, first.scan(/\[State \d+\]/).length, "#{name} counterexample was not shortest in its deterministic model"
      end
      assert_equal 12, compared
      puts "QUINT=#{quint_version} GRID=#{compared} COUNTEREXAMPLES=REPLAYED SHORTEST=1,2 CASES=#{compared_pairs.join(',')}"
    end
  end
end
