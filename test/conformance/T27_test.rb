# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'

class T27LoopInvariantTest < Minitest::Test
  def test_canonical_sum_loop_is_proved_for_arbitrary_finite_integer_sequences
    result = RubyVow::Verification::LoopChecker.new.check(loop_source)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert result[:obligations].first.dig(:evidence, :lean_valid)
    assert_includes result[:obligations].first.dig(:evidence, :lean_source), 'theorem rubyvow_loop_sum'
    assert_includes result[:obligations].first.dig(:evidence, :lean_source), 'theorem rubyvow_list_take_step'
    assert_includes result[:obligations].first.dig(:evidence, :lean_source), 'theorem rubyvow_source_body_step'
    assert_equal %w[sum:loop_invariant_init sum:loop_invariant_step sum:loop_exit_post sum:loop_index_safety sum:loop_total_decrease],
      result[:obligations].map { |obligation| obligation[:id] }
    assert result[:obligations].all? { |obligation| obligation[:evidence][:theorem_name] && obligation[:status] == 'CONDITIONAL' }
    lowering = result.dig(:obligations, 0, :evidence, :lowered_model)
    assert_equal :while, lowering.fetch(:kind)
    assert_equal 'original', lowering.fetch(:ghost)
    assert_equal 'i', lowering.fetch(:index)
    assert_equal 'acc', lowering.fetch(:accumulator)
    assert_equal Digest::SHA256.hexdigest(JSON.generate(lowering)), result.dig(:obligations, 0, :evidence, :lowering_digest)
    assert_includes result.dig(:obligations, 0, :evidence, :lean_source), 'rubyvowSourceGhostName : String := "original"'
    assert_includes result.dig(:obligations, 0, :evidence, :lean_source), 'size - (index + 1) < size - index'
    refute_includes result[:obligations].first.dig(:evidence, :used_axioms), 'sorryAx'
  end

  def test_core_check_reports_the_source_derived_conditional_loop_result
    Dir.mktmpdir('rubyvow-t27') do |dir|
      path = File.join(dir, 'sum.rbv')
      File.write(path, loop_source)
      report = RubyVow::Core.check(path)
      assert_equal 'CONDITIONAL', report[:status], report.inspect
      assert_equal ['sum'], report[:target]
      assert_equal 'CONDITIONAL', report[:obligations].first[:status]
    end
  end

  def test_core_routes_missing_loop_decreases_to_the_specific_diagnostic
    Dir.mktmpdir('rubyvow-t27-missing-decreases') do |dir|
      path = File.join(dir, 'sum.rbv')
      source = loop_source.lines.reject { |line| line.strip.start_with?('decreases ') }.join
      File.write(path, source)
      report = RubyVow::Core.check(path)
      assert_equal 'ERROR', report[:status], report.inspect
      assert_includes report[:errors].map { |error| error[:code] }, 'MISSING_DECREASES'
    end
  end

  def test_initial_accumulator_shift_has_a_replayed_counterexample
    mutant = loop_source.sub('acc = 0', 'acc = 1')
    result = RubyVow::Verification::LoopChecker.new.check(mutant)
    assert_equal 'REFUTED', result[:status]
    assert_equal({ sequence: [0], actual_result: 1, expected_result: 0 }, result.dig(:obligations, 0, :counterexample))
  end

  def test_each_with_index_lowering_proves_the_same_arbitrary_length_sum
    source = loop_source.sub(/^  i = 0\n/, '').sub(/^  while i < xs.size\n/, "  xs.each_with_index do |x, i|\n")
      .sub('invariant 0 <= i && i <= original.size', 'invariant 0 <= i && i < original.size')
      .sub('acc = acc + xs[i]', 'acc = acc + x').sub("i = i + 1\n", '')
    result = RubyVow::Verification::LoopChecker.new.check(source)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert result[:obligations].first.dig(:evidence, :lean_valid)
    assert_equal :each, result.dig(:obligations, 0, :evidence, :lowered_model, :kind)
    assert_equal 'x', result.dig(:obligations, 0, :evidence, :lowered_model, :item)
    assert_includes result.dig(:obligations, 0, :assumptions), 'each_with_index yields the immutable sequence element at its yielded index'
  end

  def test_source_invariant_order_is_irrelevant_but_each_obligation_is_bound
    reversed = loop_source.sub(
      "    invariant 0 <= i && i <= original.size\n    invariant acc == original.take(i).sum",
      "    invariant acc == original.take(i).sum\n    invariant 0 <= i && i <= original.size"
    )
    result = RubyVow::Verification::LoopChecker.new.check(reversed)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal [:while, 'xs', 'original', 'i', 'acc'], result.dig(:obligations, 0, :evidence, :lowered_model).values_at(
      :kind, :sequence, :ghost, :index, :accumulator
    )
    assert result[:obligations].all? { |item| item.dig(:evidence, :kernel_valid) }
  end

  def test_decrease_mutation_is_rejected_even_when_other_loop_text_is_unchanged
    mutant = loop_source.sub('decreases original.size - i', 'decreases original.size - i - 1')
    result = RubyVow::Verification::LoopChecker.new.check(mutant)
    assert_equal 'ERROR', result[:status]
    assert_includes result.fetch(:errors).map { |error| error[:code] }, 'INVALID_DECREASES'
  end

  def test_loop_locals_are_derived_from_source_not_hard_coded_names
    renamed = loop_source.gsub('original', 'snapshot').gsub(/\bi\b/, 'position').gsub(/\bacc\b/, 'total')
    result = RubyVow::Verification::LoopChecker.new.check(renamed)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert result[:obligations].first.dig(:evidence, :lean_valid)
  end

  def test_loop_parser_accepts_equivalent_assignment_forms_and_initialization_order
    source = loop_source
      .sub('total def sum(xs: Seq[Integer]) -> Integer', 'total   def sum( xs : Seq[ Integer ] ) -> Integer')
      .gsub(/\bi\b/, 'position')
      .gsub(/\bacc\b/, 'total')
      .sub("  position = 0\n  total = 0", "  total = 0\n  position = 0")
      .sub('total = total + xs[position]', 'total += xs[position]')
      .sub('position = position + 1', 'position += 1')
    result = RubyVow::Verification::LoopChecker.new.check(source)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal 'position', result.dig(:obligations, 0, :evidence, :parsed_source, :index)
    assert_equal 'total', result.dig(:obligations, 0, :evidence, :parsed_source, :accumulator)
  end

  def test_commutative_accumulator_update_is_lowered_from_the_observed_source_order
    left_first = loop_source.sub('acc = acc + xs[i]', 'acc = xs[i] + acc')
    result = RubyVow::Verification::LoopChecker.new.check(left_first)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal :left, result.dig(:obligations, 0, :evidence, :lowered_model, :update_order)
    assert_includes result.dig(:obligations, 0, :evidence, :lean_source), 'item + acc = xs[index]'
    assert result.dig(:obligations, 0, :evidence, :kernel_valid)
  end

  def test_source_binding_requires_the_loop_input_and_ghost_not_to_escape
    wrong_parameter = loop_source.sub('sum(xs: Seq[Integer])', 'sum(values: Seq[Integer])')
    assert_equal 'ERROR', RubyVow::Verification::LoopChecker.new.check(wrong_parameter)[:status]

    ghost_in_guard = loop_source.sub('while i < xs.size', 'while i < original.size')
    assert_equal 'ERROR', RubyVow::Verification::LoopChecker.new.check(ghost_in_guard)[:status]

    ghost_in_io = loop_source.sub("  acc\nend", "  puts original\n  acc\nend")
    rejected = RubyVow::Verification::LoopChecker.new.check(ghost_in_io)
    assert_equal 'ERROR', rejected[:status]
    assert_includes rejected.dig(:errors).map { |error| error[:code] }, 'GHOST_ESCAPE'

    ghost_in_exception = loop_source.sub("  acc\nend", "  raise original.size\n  acc\nend")
    escaped_exception = RubyVow::Verification::LoopChecker.new.check(ghost_in_exception)
    assert_equal 'ERROR', escaped_exception[:status]
    assert_includes escaped_exception.dig(:errors).map { |error| error[:code] }, 'GHOST_ESCAPE'

    ghost_alias = loop_source.sub('ghost original = xs', 'ghost xs = xs')
      .gsub('original.size', 'xs.size').gsub('original.take', 'xs.take')
    assert_equal 'ERROR', RubyVow::Verification::LoopChecker.new.check(ghost_alias)[:status]

    duplicate_each_binder = loop_source.sub(/^  i = 0\n/, '').sub(/^  while i < xs.size\n/, "  xs.each_with_index do |i, i|\n")
      .sub('invariant 0 <= i && i <= original.size', 'invariant 0 <= i && i < original.size')
      .sub('acc = acc + xs[i]', 'acc = acc + i').sub("i = i + 1\n", '')
    assert_equal 'ERROR', RubyVow::Verification::LoopChecker.new.check(duplicate_each_binder)[:status]
  end

  def test_additional_method_heredoc_decoy_and_empty_fragment_fail_closed
    with_helper = "def helper\n  0\nend\n#{loop_source}"
    result = RubyVow::Verification::LoopChecker.new.check(with_helper)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'DUPLICATE_OR_TRAILING_CODE'

    heredoc = <<~'RBV'
      # rubyvow: 1.1
      decoy = <<~TEXT
        total def sum(xs: Seq[Integer]) -> Integer
          pure
          ensures result == xs.sum
          ghost original = xs
          i = 0
          acc = 0
          while i < xs.size
            invariant 0 <= i && i <= original.size
            invariant acc == original.take(i).sum
            decreases original.size - i
            acc = acc + xs[i]
            i = i + 1
          end
          acc
        end
      TEXT
      decoy
    RBV
    assert Prism.parse(heredoc).success?
    decoy_result = RubyVow::Verification::LoopChecker.new.check(heredoc)
    assert_equal 'ERROR', decoy_result[:status]

    fragment = "# rubyvow: 1\ntotal def sum(xs: Seq[Integer]) -> Integer\n  pure\n"
    fragment_result = RubyVow::Verification::LoopChecker.new.check(fragment)
    assert_equal 'ERROR', fragment_result[:status]
    assert_includes fragment_result.dig(:errors).map { |error| error[:code] }, 'UNCLOSED_METHOD'
  end

  def test_missing_decrease_bad_invariant_and_out_of_bounds_mutants_are_rejected
    missing_decrease = loop_source.lines.reject { |line| line.strip.start_with?('decreases ') }.join
    assert_includes RubyVow::Verification::LoopChecker.new.check(missing_decrease).dig(:errors).map { |e| e[:code] }, 'MISSING_DECREASES'

    bad_invariant = loop_source.sub('0 <= i && i <= original.size', '0 <= i')
    assert_includes RubyVow::Verification::LoopChecker.new.check(bad_invariant).dig(:errors).map { |e| e[:code] }, 'MISSING_INVARIANT'

    out_of_bounds = loop_source.sub('xs[i]', 'xs[i + 1]')
    assert_includes RubyVow::Verification::LoopChecker.new.check(out_of_bounds).dig(:errors).map { |e| e[:code] }, 'UNSUPPORTED_LOOP'

    reordered_body = loop_source.sub("acc = acc + xs[i]\n    i = i + 1", "i = i + 1\n    acc = acc + xs[i]")
    assert_equal 'ERROR', RubyVow::Verification::LoopChecker.new.check(reordered_body)[:status]

    side_effect = loop_source.sub("acc = acc + xs[i]", "acc = acc + xs[i]\n    puts acc")
    assert_equal 'ERROR', RubyVow::Verification::LoopChecker.new.check(side_effect)[:status]
  end

  def test_ghost_escape_cyclic_lemma_and_axiom_are_rejected
    ghost_escape = loop_source.sub("  acc\nend", "  original\nend")
    assert_includes RubyVow::Verification::LoopChecker.new.check(ghost_escape).dig(:errors).map { |e| e[:code] }, 'GHOST_ESCAPE'
    assert_includes RubyVow::Verification::LoopChecker.new.check("lemma loop_lemma\n  loop_lemma\nend\n#{loop_source}").dig(:errors).map { |e| e[:code] }, 'CYCLIC_LEMMA'
    assert_includes RubyVow::Verification::LoopChecker.new.check("axiom unsafe : True\n#{loop_source}").dig(:errors).map { |e| e[:code] }, 'UNAPPROVED_AXIOM'
  end

  def test_false_postcondition_and_trailing_or_duplicate_code_cannot_be_dropped
    wrong_post = loop_source.sub('ensures result == xs.sum', 'ensures result == 0')
    assert_equal 'ERROR', RubyVow::Verification::LoopChecker.new.check(wrong_post)[:status]
    trailing = loop_source + "\nraise 'after method'\n"
    assert_includes RubyVow::Verification::LoopChecker.new.check(trailing).dig(:errors).map { |e| e[:code] }, 'DUPLICATE_OR_TRAILING_CODE'
    duplicate = loop_source + loop_source
    assert_includes RubyVow::Verification::LoopChecker.new.check(duplicate).dig(:errors).map { |e| e[:code] }, 'DUPLICATE_OR_TRAILING_CODE'
  end

  private

  def loop_source
    <<~RBV
      # rubyvow: 1.1
      total def sum(xs: Seq[Integer]) -> Integer
        pure
        ensures result == xs.sum
        ghost original = xs
        i = 0
        acc = 0
        while i < xs.size
          invariant 0 <= i && i <= original.size
          invariant acc == original.take(i).sum
          decreases original.size - i
          acc = acc + xs[i]
          i = i + 1
        end
        acc
      end
    RBV
  end
end
