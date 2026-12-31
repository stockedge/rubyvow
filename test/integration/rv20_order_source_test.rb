# frozen_string_literal: true

require "minitest/autorun"
require_relative "support/rv20_order_source"

class RV20OrderSourceTest < Minitest::Test
  ROOT = File.expand_path("../..", __dir__)
  SOURCE = File.join(ROOT, "test", "conformance", "fixtures", "T32_order_flow.rb")
  require SOURCE

  def test_quint_transition_is_derived_from_executable_source_table
    machine = RV20OrderSource.load(SOURCE)
    assert_equal %w[pending paid shipped cancelled], machine.fetch("states")
    assert_equal %w[pay ship cancel], machine.fetch("operations")
    assert_equal ["paid", true], machine.fetch("transitions").fetch(["pending", "pay"])
    model = RV20OrderSource.quint_case(machine, initial_state: "pending", operation: "pay")
    assert_includes model, "{ status: Pending, everPaid: false }"
    assert_includes model, "order' = { status: Paid, everPaid: true }"
  end

  def test_executable_source_covers_all_twelve_state_operation_pairs
    machine = RV20OrderSource.load(SOURCE)
    pairs = machine.fetch("states").product(machine.fetch("operations"))
    assert_equal 12, pairs.length
    pairs.each do |status, operation|
      ever_paid = %w[paid shipped].include?(status)
      expected = machine.fetch("transitions")[[status, operation]] || [status, ever_paid]
      assert_equal expected, OrderFlow.apply(status, ever_paid, operation), "#{status}/#{operation}"
    end
  end

  def test_source_derived_mutant_models_preserve_non_vacuous_trace_steps
    source = File.read(SOURCE).sub(
      '["paid", "cancel"] => ["cancelled", true]',
      "[\"paid\", \"cancel\"] => [\"cancelled\", true],\n    [\"pending\", \"ship\"] => [\"shipped\", false],\n    [\"cancelled\", \"ship\"] => [\"shipped\", false]"
    )
    machine = RV20OrderSource.load_string(source)
    one_step = RV20OrderSource.quint_case(machine, initial_state: "pending", operation: "ship")
    assert_includes one_step, "order' = { status: Shipped, everPaid: false }"
    two_steps = RV20OrderSource.quint_sequence(machine, initial_state: "pending", operations: %w[cancel ship])
    assert_includes two_steps, "stepNo == 0"
    assert_includes two_steps, "stepNo == 1"
    assert_includes two_steps, "order' = if"
  end

  def test_rejects_duplicate_or_out_of_domain_source_transitions
    source = File.read(SOURCE).sub(
      '["paid", "cancel"] => ["cancelled", true]',
      "[\"paid\", \"cancel\"] => [\"cancelled\", true],\n    [\"unknown\", \"ship\"] => [\"shipped\", false]"
    )
    assert_raises(ArgumentError) { RV20OrderSource.load_string(source) }
  end

  def test_transition_injection_is_applied_to_source_before_model_generation
    source = RV20OrderSource.inject_transition(File.read(SOURCE), "[\"pending\", \"ship\"] => [\"shipped\", false]")
    machine = RV20OrderSource.load_string(source)
    assert_equal ["shipped", false], machine.fetch("transitions").fetch(["pending", "ship"])
    assert_includes RV20OrderSource.quint_case(machine, initial_state: "pending", operation: "ship"),
      "order' = { status: Shipped, everPaid: false }"
  end
end
