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
    assert result[:obligations].all? { |item| item[:basis] == 'conditional' && item[:assumptions].any? }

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

  def test_generic_parameter_instantiation_rechecks_equality_laws_and_rejects_unproved_service_types
    renamed = stack_source.gsub(/\bT\b/, 'Element')
    result = @checker.check(renamed, instantiations: %w[Integer String])
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal 'Element', result.dig(:generic_parameter, :name)
    instances = result[:obligations].select { |item| item[:id].include?(':generic_instantiation') }
    assert_equal %w[Integer String], instances.map { |item| item[:instantiation] }
    assert instances.all? { |item| item[:status] == 'CONDITIONAL' && item.dig(:evidence, :lean_valid) }
    assert_equal %w[preconditions guarantees effects termination equality_laws], instances.first.dig(:evidence, :obligation_classes)
    assert_includes instances.first.dig(:evidence, :equality_laws), 'reflexivity'
    assert_equal 'value: Integer', instances.first.dig(:evidence, :instantiated_methods, 'push', :parameters)
    assert_equal 'Integer', instances.first.dig(:evidence, :instantiated_methods, 'pop', :return_type)
    assert_includes instances.first.dig(:evidence, :termination).fetch(:status), 'CONDITIONAL'
    assert_equal 'value: Element', result.dig(:generic_parameter, :method_templates, 'push', :parameters)
    assert_equal 'Element', result.dig(:generic_parameter, :method_templates, 'pop', :return_type)
    assert_equal 'conditional', instances.first[:basis]
    assert_equal Digest::SHA256.hexdigest(instances.first.dig(:evidence, :lean_source).b), instances.first[:artifact_digest]

    unsupported = @checker.check(renamed, instantiations: ['CustomComparable'])
    assert_equal 'UNKNOWN', unsupported[:status]
    assert_includes unsupported[:obligations].last[:reason_codes], 'GENERIC_INSTANTIATION_UNPROVEN'

    constrained = @checker.check(stack_source.sub('Stack[T]', 'Stack[T: ComparableService]'))
    assert_equal 'ERROR', constrained[:status]
    assert_includes constrained.dig(:errors).map { |error| error[:code] }, 'STACK_GENERIC_CONSTRAINT_UNVERIFIED'

    duplicate = @checker.check(renamed, instantiations: %w[Integer Integer])
    assert_equal 'ERROR', duplicate[:status]
    assert_includes duplicate.dig(:errors).map { |error| error[:code] }, 'STACK_INSTANTIATION_DUPLICATE'

    shadowed_return = @checker.check(stack_source.gsub('Stack[T]', 'Stack[Unit]'))
    assert_equal 'ERROR', shadowed_return[:status]
    assert_includes shadowed_return.dig(:errors).map { |error| error[:code] }, 'STACK_GENERIC_PARAMETER_RESERVED'
  end

  def test_concrete_sequence_snapshots_are_deeply_immutable_but_mutable_t_aliases_are_out_of_scope
    stack = RubyVow::Verification::StackModel::RuntimeStack.new
    value = ['initial']
    stack.push(value)
    snapshot = stack.model

    value << 'mutated through caller alias'

    assert_equal [['initial']], snapshot.values
    assert snapshot.values.first.frozen?
    assert_equal [['initial', 'mutated through caller alias']], stack.model.values
    assert_includes @checker.check(stack_source).dig(:obligations, 0, :assumptions),
      'T values remain stable while stored; mutation through aliases is outside this model'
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

    extra_post = stack_source.sub("ensures model.items == old(model.items).append(value)",
      "ensures model.items == old(model.items).append(value)\n    ensures model.items.size >= 0")
    result = @checker.check(extra_post)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_PUSH_CONTRACT_COVERAGE'

    false_push_post = stack_source.sub('ensures model.items == old(model.items).append(value)',
      "ensures false\n    ensures model.items == old(model.items).append(value)")
    result = @checker.check(false_push_post)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_PUSH_CONTRACT_COVERAGE'

    extra_pop_pre = stack_source.sub('requires model.items.size > 0',
      "requires model.items.size > 0\n    requires value == value")
    result = @checker.check(extra_pop_pre)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_POP_CONTRACT_COVERAGE'

    false_pop_post = stack_source.sub('ensures result == old(model.items).last',
      "ensures false\n    ensures result == old(model.items).last")
    result = @checker.check(false_pop_post)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_POP_CONTRACT_COVERAGE'
  end

  def test_array_and_linked_implementations_share_the_seq_model_and_implementation_mutation_is_rejected
    linked = @checker.check(linked_stack_source)
    assert_equal 'CONDITIONAL', linked[:status], linked.inspect
    assert_equal %w[LinkedStack.push:model_correspondence LinkedStack.pop:model_correspondence], linked[:obligations].map { |item| item[:id] }
    assert linked[:obligations].all? { |item| item.dig(:evidence, :lean_valid) }
    assert_includes linked.dig(:obligations, 0, :evidence, :lean_source), 'rubyvow_linkedModel'
    assert_includes linked.dig(:obligations, 0, :assumptions),
      'the external Node primitive stores value and next exactly as the checked constructor and field accesses specify'
    assert_includes linked.dig(:obligations, 0, :trusted_components), 'Node primitive semantics'

    linked_integer = @checker.check(linked_stack_source, instantiations: ['Integer'])
    linked_instance = linked_integer[:obligations].find { |item| item[:id] == 'LinkedStack[Integer]:generic_instantiation' }
    refute_nil linked_instance
    assert_equal 'CONDITIONAL', linked_instance[:status]
    assert_includes linked_instance[:assumptions].first, 'Ruby Array#=='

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

  def test_unmatched_end_and_nested_class_are_not_accepted_by_the_source_grammar
    unmatched = stack_source.sub("  end\nend\n", "  end\nend\nend\n")
    result = @checker.check(unmatched)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_SOURCE_STRUCTURE'

    nested = stack_source.sub("  verified def push", "  verified class Stack[T]\n    verified def push")
    result = @checker.check(nested)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_SOURCE_STRUCTURE'
  end

  def test_surplus_models_and_mixed_representations_are_rejected_but_trailing_blanks_are_valid
    result = @checker.check(stack_source + "\n\n")
    assert_equal 'CONDITIONAL', result[:status], result.inspect

    extra_model = stack_source.sub("model items -> Seq[T] = snapshot(@items)",
      "model items -> Seq[T] = snapshot(@items)\n  model items -> Seq[T] = reverse(snapshot(@items))")
    result = @checker.check(extra_model)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_MODEL_DECLARATION'

    mixed_fields = linked_stack_source.sub("@head: Node[T]?", "@head: Node[T]?\n  @items: Array[T]")
    result = @checker.check(mixed_fields)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_MODEL_REPRESENTATION'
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
