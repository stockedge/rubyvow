# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../lib/rubyvow/core'

class T47StackSequenceModelTest < Minitest::Test
  def setup
    @checker = RubyVow::Verification::StackModel.new
  end

  def test_generic_stack_push_pop_correspond_to_the_seq_model
    result = @checker.check(stack_source)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal %w[Stack.push:model_correspondence Stack.pop:model_correspondence], result[:obligations].map { |item| item[:id] }
    assert result[:obligations].all? { |item| item.dig(:evidence, :lean_valid) }

    stack = RubyVow::Verification::StackModel::RuntimeStack.new
    assert_nil stack.push('first')
    assert_nil stack.push('second')
    assert_equal ['first', 'second'], stack.model.values
    assert_equal 'second', stack.pop
    assert_equal ['first'], stack.model.values
    assert_equal 'first', stack.pop
    assert_empty stack.model.values
    assert_raises(IndexError) { stack.pop }
  end

  def test_stack_model_requires_selected_20_dialect
    result = @checker.check(stack_source.sub('# rubyvow: 2.0', '# rubyvow: 1.2'))
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_MODEL_DIALECT'
  end

  def test_array_leak_reverse_append_assumed_law_and_effect_increase_are_rejected
    leaked = stack_source.sub("    nil\n", "    @items\n")
    result = @checker.check(leaked)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_ARRAY_LEAK'

    reversed = stack_source.sub('old(model.items).append(value)', 'value.append(old(model.items))')
    result = @checker.check(reversed)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_PUSH_CONTRACT'

    assumed = stack_source.sub('model items -> Seq[T] = snapshot(@items)', "model items -> Seq[T] = snapshot(@items)\n  assume T: ComparableService")
    result = @checker.check(assumed)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_MODEL_ASSUMPTION'

    effectful = stack_source.sub("modifies @items\n    ensures model.items == old(model.items).append(value)",
                                  "modifies @items\n    writes wall_time\n    ensures model.items == old(model.items).append(value)")
    result = @checker.check(effectful)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_EFFECT_INCREASE'
  end

  def test_array_and_linked_implementations_share_the_seq_model_and_implementation_mutation_is_rejected
    linked = @checker.check(linked_stack_source)
    assert_equal 'CONDITIONAL', linked[:status], linked.inspect
    assert_equal %w[LinkedStack.push:model_correspondence LinkedStack.pop:model_correspondence], linked[:obligations].map { |item| item[:id] }

    stack = RubyVow::Verification::StackModel::LinkedRuntimeStack.new
    assert_nil stack.push('first')
    assert_nil stack.push('second')
    assert_equal ['first', 'second'], stack.model.values
    assert_equal 'second', stack.pop
    assert_equal ['first'], stack.model.values

    # Contract and model stay fixed; only the linked implementation loses its
    # previous head, so the source translator must reject the mismatch.
    mutated = linked_stack_source.sub('Node.new(value, @head)', 'Node.new(value, nil)')
    rejected = @checker.check(mutated)
    assert_equal 'ERROR', rejected[:status]
    assert_includes rejected.dig(:errors).map { |error| error[:code] }, 'STACK_REPRESENTATION_MISMATCH'
  end

  private

  def stack_source
    <<~RBV
      # rubyvow: 2.0
      verified class Stack[T]
        @items: Array[T]
        model items -> Seq[T] = snapshot(@items)
        verified def push(value: T) -> Unit
          modifies @items
          ensures model.items == old(model.items).append(value)
          @items.push(value)
          nil
        end
        verified def pop() -> T
          requires model.items.size > 0
          modifies @items
          ensures result == old(model.items).last
          ensures model.items == old(model.items).drop_last
          @items.pop
        end
      end
    RBV
  end

  def linked_stack_source
    <<~RBV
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
  end
end
