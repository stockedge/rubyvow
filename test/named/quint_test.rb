# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "rubyvow/analysis/state_machine"
require "rubyvow/frontend/source"
require_relative "suite_support"

class NamedQuintTest < Minitest::Test
  include NamedSuiteSupport

  class GuardedOrderProjection
    def pay!(state:, approved:, count:)
      return { accepted: false, state: state } unless state == "Pending" && (approved || count >= 2 && !approved)
      { accepted: true, state: "Paid" }
    end

    def ship!(state:)
      state == "Paid" ? { accepted: true, state: "Shipped" } : { accepted: false, state: state }
    end
  end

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

  def test_typed_inputs_guarded_transitions_and_unknown_events_match_ruby_projection
    quint = ENV["RUBYVOW_QUINT"]
    quint ||= File.expand_path("../../../../work/review-quint-cli/node_modules/.bin/quint.cmd", __dir__)
    source = <<~'RBV'
      # rubyvow: 1.2
      machine OrderFlow
        states Pending, Paid
        initial Pending
        inputs approved: Bool, count: Integer[0..3]
        transition pay from Pending to Paid via NamedQuintTest::GuardedOrderProjection#pay! when approved || count >= 2 && !approved
        invariant !visited(Paid) || approved || count >= 2
      end
    RBV
    ruby_source = <<~'RUBY'
      class NamedQuintTest
        class GuardedOrderProjection
          def pay!(state:, approved:, count:)
            return { accepted: false, state: state } unless state == "Pending" && (approved || count >= 2 && !approved)
            { accepted: true, state: "Paid" }
          end
        end
      end
    RUBY
    parsed = RubyVow::Frontend::Source.new("guarded-order.rbv", source).parse
    assert_empty parsed.errors, parsed.errors.inspect
    machine = parsed.machines.fetch(0)
    assert_equal({ "approved" => { type: "Bool", values: [false, true] },
      "count" => { type: "Integer", minimum: 0, maximum: 3 } }, machine.fetch(:inputs))
    assert_equal "PASS", RubyVow::Analysis::StateMachine.validate_via_mapping(machine, ruby_source).fetch(:status)

    run_quint = lambda do |event, inputs|
      qnt = RubyVow::Analysis::StateMachine.quint_source(machine, initial: "Pending", event: event,
        ruby_source: ruby_source, inputs: inputs)
      refute_includes qnt, "an arbitrary event; action injected = true" if event != "pay"
      Dir.mktmpdir("rubyvow-rv20-guard") do |directory|
        path = File.join(directory, "guarded_order.qnt")
        File.write(path, qnt)
        type_out, type_err, type_status = Open3.capture3(quint, "typecheck", path)
        assert type_status.success?, "guarded Quint typecheck failed:\n#{type_err}\n#{type_out}\n#{qnt}"
        out, err, status = Open3.capture3(quint, "run", path, "--max-steps", "1", "--seed", "11",
          "--invariants", "rv_invariant_0")
        assert status.success?, "guarded Quint simulation failed:\n#{err}\n#{out}\n#{qnt}"
        out[/\[State 1\].*?state: (Pending|Paid)/m, 1] or flunk "Quint omitted final state: #{out}"
      end
    end

    cases = [false, true].product((0..3).to_a).map { |approved, count| ["pay", { "approved" => approved, "count" => count }] }
    cases << ["an arbitrary event; action injected = true", { "approved" => true, "count" => 3 }]
    cases.each do |event, inputs|
      quint_state = run_quint.call(event, inputs)
      ruby_result = if event == "pay"
                      self.class::GuardedOrderProjection.new.pay!(state: "Pending", **inputs.transform_keys(&:to_sym))
                    else
                      { accepted: false, state: "Pending" }
                    end
      model_result = RubyVow::Analysis::StateMachine.project(machine, state: "Pending", event: event, inputs: inputs)
      assert_equal ruby_result.fetch(:state), quint_state
      assert_equal ruby_result.fetch(:accepted), model_result.fetch(:accepted)
      assert_equal ruby_result.fetch(:state), model_result.fetch(:state)
    end

    invalid_inputs = RubyVow::Analysis::StateMachine.project(machine, state: "Pending", event: "pay",
      inputs: { "approved" => true, "count" => 4 })
    assert_equal "UNKNOWN", invalid_inputs.fetch(:status)
    unsupported_guard = source.sub('count >= 2', 'count + 1 >= 2')
    unsupported = RubyVow::Frontend::Source.new("guarded-order-unsupported.rbv", unsupported_guard).parse
    assert_includes unsupported.errors.map { |item| item.fetch(:code) }, 'STATE_MACHINE_GUARD_UNSUPPORTED'
    reserved_event = source.sub('transition pay', 'transition unknown_event')
    reserved = RubyVow::Frontend::Source.new("guarded-order-reserved.rbv", reserved_event).parse
    assert_includes reserved.errors.map { |item| item.fetch(:code) }, 'STATE_MACHINE_EVENT_RESERVED'
    reserved_input = source.sub('approved: Bool', 'operation: Bool').sub('when approved', 'when operation')
    reserved = RubyVow::Frontend::Source.new("guarded-order-input-collision.rbv", reserved_input).parse
    assert_includes reserved.errors.map { |item| item.fetch(:code) }, 'STATE_MACHINE_INPUT_RESERVED'

    mutant_source = source.sub('count >= 2', 'count > 2')
    mutant_machine = RubyVow::Frontend::Source.new("guarded-order-mutant.rbv", mutant_source).parse.machines.fetch(0)
    mutant_qnt = RubyVow::Analysis::StateMachine.quint_source(mutant_machine, initial: "Pending", event: "pay",
      ruby_source: ruby_source, inputs: { "approved" => false, "count" => 2 })
    Dir.mktmpdir("rubyvow-rv20-guard-mutant") do |directory|
      path = File.join(directory, "guarded_order_mutant.qnt")
      File.write(path, mutant_qnt)
      out, err, status = Open3.capture3(quint, "run", path, "--max-steps", "1", "--seed", "11")
      assert status.success?, "guard mutant Quint run failed:\n#{err}\n#{out}"
      mutant_state = out[/\[State 1\].*?state: (Pending|Paid)/m, 1]
      ruby_expected = self.class::GuardedOrderProjection.new.pay!(state: "Pending", approved: false, count: 2).fetch(:state)
      refute_equal ruby_expected, mutant_state, "guard mutation should disagree with the Ruby via projection"
    end

    unguarded_source = source.sub(' when approved || count >= 2 && !approved', '')
    unguarded_machine = RubyVow::Frontend::Source.new("unguarded-mutant.rbv", unguarded_source).parse.machines.fetch(0)
    unguarded_qnt = RubyVow::Analysis::StateMachine.quint_source(unguarded_machine, initial: "Pending", event: "pay",
      ruby_source: ruby_source, inputs: { "approved" => false, "count" => 0 })
    Dir.mktmpdir("rubyvow-rv20-history-mutant") do |directory|
      path = File.join(directory, "unguarded_mutant.qnt")
      File.write(path, unguarded_qnt)
      out, err, status = Open3.capture3(quint, "run", path, "--max-steps", "1", "--seed", "11",
        "--invariants", "rv_invariant_0")
      refute status.success?, "Quint must reject a history that reaches Paid without approval:\n#{out}\n#{err}"
      assert_match(/rv_invariant_0|invariant/i, out + err)
    end
  end

  def test_full_nondeterministic_quint_model_reaches_history_across_events
    quint = ENV["RUBYVOW_QUINT"]
    quint ||= File.expand_path("../../../../work/review-quint-cli/node_modules/.bin/quint.cmd", __dir__)
    source = <<~'RBV'
      # rubyvow: 1.2
      machine OrderFlow
        states Pending, Paid, Shipped
        initial Pending
        inputs approved: Bool
        transition pay from Pending to Paid via NamedQuintTest::GuardedOrderProjection#pay! when approved
        transition ship from Paid to Shipped via NamedQuintTest::GuardedOrderProjection#ship!
        invariant !visited(Shipped) || visited(Paid)
      end
    RBV
    ruby_source = <<~'RUBY'
      class NamedQuintTest
        class GuardedOrderProjection
          def pay!(state:, approved:)
            return { accepted: false, state: state } unless state == "Pending" && approved
            { accepted: true, state: "Paid" }
          end
          def ship!(state:)
            state == "Paid" ? { accepted: true, state: "Shipped" } : { accepted: false, state: state }
          end
        end
      end
    RUBY
    parsed = RubyVow::Frontend::Source.new("order-history.rbv", source).parse
    assert_empty parsed.errors, parsed.errors.inspect
    machine = parsed.machines.fetch(0)
    assert_equal "PASS", RubyVow::Analysis::StateMachine.validate_via_mapping(machine, ruby_source).fetch(:status)
    projection = GuardedOrderProjection.new
    compared = RubyVow::Analysis::StateMachine.compare_ruby_projection(machine, ruby_projector: lambda do |state:, event:, inputs:, history:, via:|
      case event
      when "pay"
        projection.pay!(state: state, approved: inputs.fetch("approved"), count: 0)
      when "ship"
        projection.ship!(state: state)
      else
        { accepted: false, state: state }
      end
    end)
    assert_equal "PASS", compared.fetch(:status)
    assert_equal "PASS", compared.fetch(:model_to_ruby)
    assert_equal "PASS", compared.fetch(:ruby_to_model)
    assert_equal true, compared.fetch(:complete)
    assert_equal "none", compared.fetch(:fairness)
    assert_operator compared.fetch(:reachable_configurations_checked), :>=, 3
    assert_equal compared.fetch(:reachable_configurations_checked) * 3 * 2, compared.fetch(:projection_cells_checked)

    preservation_mutant = RubyVow::Analysis::StateMachine.compare_ruby_projection(machine, ruby_projector: lambda do |state:, event:, inputs:, history:, via:|
      if event == "unknown_event"
        { accepted: false, state: "Paid" }
      elsif event == "pay"
        projection.pay!(state: state, approved: inputs.fetch("approved"), count: 0)
      else
        projection.ship!(state: state)
      end
    end)
    assert_equal "REFUTED", preservation_mutant.fetch(:status)
    assert_equal true, preservation_mutant.fetch(:shortest_counterexample)
    assert_equal 1, preservation_mutant.fetch(:trace).length
    assert_equal "unknown_event", preservation_mutant.fetch(:counterexample).fetch(:event)
    assert_equal "Pending", preservation_mutant.fetch(:counterexample).fetch(:model).fetch(:state)
    assert_equal "Paid", preservation_mutant.fetch(:counterexample).fetch(:ruby).fetch(:state)

    seed = "0"
    depth = 3
    metadata = RubyVow::Analysis::StateMachine.model_metadata(machine, seed: seed, depth: depth)
    assert_equal seed, metadata.fetch(:seed)
    assert_equal depth, metadata.fetch(:depth)
    assert_equal 3, metadata.fetch(:event_choices_per_step)
    assert_equal 6, metadata.fetch(:explored_transition_choices_per_step)
    assert_equal true, metadata.fetch(:visited_history)
    qnt = RubyVow::Analysis::StateMachine.quint_model(machine, ruby_source: ruby_source)
    assert_includes qnt, "operation' = pay"
    assert_includes qnt, "operation' = ship"
    assert_includes qnt, "operation' = unknown_event"

    Dir.mktmpdir("rubyvow-rv20-sequence") do |directory|
      path = File.join(directory, "order_history.qnt")
      trace_path = File.join(directory, "trace_{seq}.itf.json")
      File.write(path, qnt)
      type_out, type_err, type_status = Open3.capture3(quint, "typecheck", path)
      assert type_status.success?, "nondeterministic Quint typecheck failed:\n#{type_err}\n#{type_out}\n#{qnt}"
      out, err, status = Open3.capture3(quint, "run", path, "--max-steps", depth.to_s,
        "--max-samples", "1", "--seed", seed, "--observation", "state == Shipped",
        "--invariants", "rv_invariant_0", "--out-itf", trace_path)
      assert status.success?, "Quint did not find a valid paid-to-shipped history:\n#{err}\n#{out}"
      assert_match(/Shipped/, out)
      assert_equal 1, Dir[File.join(directory, "trace_*.itf.json")].length
      rows = out.scan(/\[State \d+\]\s*\{(.*?)\}/m).flatten.map do |body|
        { state: body[/\bstate: (Pending|Paid|Shipped)\b/, 1],
          event: body[/\boperation: (pay|ship|unknown_event)\b/, 1],
          approved: body[/\bapproved: (true|false)\b/, 1] == 'true' }
      end
      assert_operator rows.length, :>, 1
      rows.drop(1).each_with_index do |row, offset|
        previous_state = rows.fetch(offset).fetch(:state)
        ruby_result = case row.fetch(:event)
                      when 'pay'
                        GuardedOrderProjection.new.pay!(state: previous_state, approved: row.fetch(:approved), count: 0)
                      when 'ship'
                        GuardedOrderProjection.new.ship!(state: previous_state)
                      else
                        { accepted: false, state: previous_state }
                      end
        assert_equal ruby_result.fetch(:state), row.fetch(:state), "Ruby/Quint projection mismatch in sequence row #{offset + 1}: #{out}"
      end
      assert_equal 'Shipped', rows.last.fetch(:state)
      assert_includes out, 'visited: Set(Paid, Pending, Shipped)'
    end

    mutant_source = source.sub("when approved", "when !approved")
    mutant = RubyVow::Frontend::Source.new("order-history-mutant.rbv", mutant_source).parse
    assert_empty mutant.errors, mutant.errors.inspect
    rejected_map = RubyVow::Analysis::StateMachine.validate_via_mapping(mutant.machines.fetch(0), ruby_source)
    assert_equal "PASS", rejected_map.fetch(:status)
    ruby_false = GuardedOrderProjection.new.pay!(state: "Pending", approved: false, count: 0)
    model_false = RubyVow::Analysis::StateMachine.project(mutant.machines.fetch(0), state: "Pending", event: "pay", inputs: { "approved" => false })
    refute_equal ruby_false.fetch(:accepted), model_false.fetch(:accepted)
    mutant_qnt = RubyVow::Analysis::StateMachine.quint_source(mutant.machines.fetch(0), initial: "Pending", event: "pay",
      ruby_source: ruby_source, inputs: { "approved" => false })
    Dir.mktmpdir("rubyvow-rv20-sequence-mutant") do |directory|
      path = File.join(directory, "order_history_mutant.qnt")
      File.write(path, mutant_qnt)
      out, err, status = Open3.capture3(quint, "run", path, "--max-steps", "1", "--seed", "42")
      assert status.success?, "mutant Quint run failed:\n#{err}\n#{out}"
      mutant_state = out[/\[State 1\].*?state: (Pending|Paid|Shipped)/m, 1]
      assert_equal "Paid", mutant_state
      assert_equal "Pending", ruby_false.fetch(:state)
    end
    assert_equal "Paid", RubyVow::Analysis::StateMachine.project(machine, state: "Pending", event: "pay",
      inputs: { "approved" => true }).fetch(:state)
  end
end
