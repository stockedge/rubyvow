# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "rubyvow/analysis/state_machine"
require "rubyvow/frontend/source"
require_relative "suite_support"

class NamedQuintTest < Minitest::Test
  include NamedSuiteSupport

  def test_quint_replay_and_all_rails_state_operation_pairs
    quint = ENV["RUBYVOW_QUINT"]
    assert quint && File.file?(quint), "quint named suite requires an explicit Quint CLI path"
    output, error, status = Open3.capture3(quint, "--version")
    assert status.success?, "Quint CLI failed to launch: #{error}"
    assert_match(/\A\d+\.\d+\.\d+\s*\z/, output)
    run_conformance("T32_test.rb")
  end

  def test_source_machine_generates_quint_and_checks_via_mappings
    quint = ENV["RUBYVOW_QUINT"]
    quint ||= File.expand_path("../../../../work/review-quint-cli/node_modules/.bin/quint.cmd", __dir__)
    assert File.file?(quint), "RV20 source machine check requires the local Quint CLI at #{quint}"
    source = <<~'RBV'
      # rubyvow: 1.2
      machine OrderFlow
        states Pending, Paid, Shipped
        initial Pending
        transition pay from Pending to Paid via Order#pay!
        transition ship from Paid to Shipped via Order#ship!
        invariant !visited(Shipped) || visited(Paid)
      end
    RBV
    ruby_source = <<~'RUBY'
      class Order
        def pay!; end
        def ship!; end
      end
    RUBY
    parsed = RubyVow::Frontend::Source.new("order-flow.rbv", source).parse
    assert_empty parsed.errors, parsed.errors.inspect
    machine = parsed.machines.fetch(0)
    mapping = RubyVow::Analysis::StateMachine.validate_via_mapping(machine, ruby_source)
    assert_equal "PASS", mapping.fetch(:status), mapping.inspect
    missing_mapping = RubyVow::Analysis::StateMachine.validate_via_mapping(machine, ruby_source.sub("def pay!", "def payment!"))
    assert_equal "UNKNOWN", missing_mapping.fetch(:status)
    assert_includes missing_mapping.dig(:errors, 0, :code), "VIA_MAPPING_MISSING"

    run_machine = lambda do |model, expected_state|
      qnt = RubyVow::Analysis::StateMachine.quint_source(model, initial: "Pending", event: "pay", ruby_source: ruby_source)
      Dir.mktmpdir("rubyvow-rv20-quint") do |directory|
        path = File.join(directory, "order_flow.qnt")
        File.write(path, qnt)
        type_out, type_err, type_status = Open3.capture3(quint, "typecheck", path)
        assert type_status.success?, "Quint typecheck failed:\n#{type_err}\n#{type_out}\n#{qnt}"
        run_out, run_err, run_status = Open3.capture3(quint, "run", path,
          "--max-steps", "1", "--seed", "11", "--invariants", "rv_invariant_0")
        assert run_status.success?, "Quint run failed:\n#{run_err}\n#{run_out}\n#{qnt}"
        state = run_out[/\[State 1\].*?state: (Pending|Paid|Shipped)/m, 1]
        assert_equal expected_state, state, run_out
      end
    end
    run_machine.call(machine, "Paid")

    mutant_source = source.sub("to Paid via", "to Pending via")
    mutant = RubyVow::Frontend::Source.new("order-flow-mutant.rbv", mutant_source).parse
    assert_empty mutant.errors, mutant.errors.inspect
    run_machine.call(mutant.machines.fetch(0), "Pending")

    invariant_mutant_source = source.sub("to Paid via", "to Shipped via")
    invariant_mutant = RubyVow::Frontend::Source.new("order-flow-invariant-mutant.rbv", invariant_mutant_source).parse
    assert_empty invariant_mutant.errors, invariant_mutant.errors.inspect
    invariant_qnt = RubyVow::Analysis::StateMachine.quint_source(invariant_mutant.machines.fetch(0),
      initial: "Pending", event: "pay", ruby_source: ruby_source)
    Dir.mktmpdir("rubyvow-rv20-quint-mutant") do |directory|
      path = File.join(directory, "order_flow_mutant.qnt")
      File.write(path, invariant_qnt)
      out, err, status = Open3.capture3(quint, "run", path,
        "--max-steps", "1", "--seed", "11", "--invariants", "rv_invariant_0")
      refute status.success?, "Quint accepted a transition mutant that violates the source invariant:\n#{out}\n#{err}"
      assert_match(/rv_invariant_0|invariant/i, out + err)
    end
  end
end
