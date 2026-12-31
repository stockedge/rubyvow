# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/core"
require_relative "suite_support"

class NamedModelsTest < Minitest::Test
  include NamedSuiteSupport

  def test_array_and_linked_stack_seq_correspondence_controls_replay
    run_conformance("T47_test.rb")
  end

  def test_linked_push_mutation_is_rejected_with_the_model_contract_unchanged
    source = <<~RBV
      # rubyvow: 2.0
      verified class LinkedStack[T]
        @head: Node[T]?
        model items -> Seq[T] = reverse(traverse(@head))
        verified def push(value: T) -> Unit
          modifies @head
          ensures model.items == old(model.items).append(value)
          @head = Node.new(value, @head)
          nil
        end
        verified def pop() -> T
          requires model.items.size > 0
          modifies @head
          ensures result == old(model.items).last
          ensures model.items == old(model.items).drop_last
          value = @head.value
          @head = @head.next
          value
        end
      end
    RBV
    mutated = source.sub("Node.new(value, @head)", "Node.new(value, nil)")
    report = RubyVow::Verification::StackModel.new.check(mutated)
    assert_equal "ERROR", report[:status]
    assert_includes report.dig(:errors).map { |item| item[:code] }, "STACK_REPRESENTATION_MISMATCH"
  end
end
