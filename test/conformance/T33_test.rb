# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../lib/rubyvow/core'

class T33EffectfulEquivalenceTest < Minitest::Test
  EQUIV = RubyVow::Analysis::EffectfulEquivalence

  def setup
    flunk 'T33 requires a real Z3 executable; set RUBYVOW_Z3' unless ENV['RUBYVOW_Z3'] && File.file?(ENV['RUBYVOW_Z3'])
  end

  def compare(left, right, inputs: [{ 'x' => 1 }])
    EQUIV.compare(left, right, target_a: 'Rule.left', target_b: 'Rule.right', inputs: inputs)
  end

  def test_same_return_with_different_external_call_is_refuted
    left = "class Rule\n def self.left(x)\n mailer.deliver(x)\n x\n end\nend"
    right = "class Rule\n def self.right(x)\n x\n end\nend"
    result = compare(left, right)
    assert_equal 'REFUTED', result[:status]
    assert_equal ['call', 'mailer', 'deliver', [1]], result.dig(:obligations, 0, :counterexample, :left, :events, 0)
  end

  def test_call_order_and_double_yield_are_observable
    left = "class Rule\n def self.left(x)\n mailer.first(x)\n store.second(x)\n x\n end\nend"
    reversed = "class Rule\n def self.right(x)\n store.second(x)\n mailer.first(x)\n x\n end\nend"
    assert_equal 'REFUTED', compare(left, reversed)[:status]

    one_yield = "class Rule\n def self.left(x)\n yield x\n x\n end\nend"
    two_yields = "class Rule\n def self.right(x)\n yield x\n yield x\n x\n end\nend"
    result = compare(one_yield, two_yields, inputs: [{ 'x' => 1, 'responses' => { 'yield' => { 'value' => 0 } } }])
    assert_equal 'REFUTED', result[:status]
    assert_equal 1, result.dig(:obligations, 0, :counterexample, :left, :events).length
    assert_equal 2, result.dig(:obligations, 0, :counterexample, :right, :events).length
  end

  def test_exception_type_and_one_sided_possible_history_are_refuted
    left = "class Rule\n def self.left(x)\n raise TypeError\n end\nend"
    right = "class Rule\n def self.right(x)\n raise ArgumentError\n end\nend"
    assert_equal 'REFUTED', compare(left, right)[:status]

    left = "class Rule\n def self.left(x)\n if x > 0\n mailer.send(x)\n else\n store.save(x)\n end\n x\n end\nend"
    right = "class Rule\n def self.right(x)\n if x > 0\n mailer.send(x)\n end\n x\n end\nend"
    result = compare(left, right, inputs: [{ 'x' => -1 }, { 'x' => 1 }])
    assert_equal 'REFUTED', result[:status]
    assert_equal({ 'x' => -1 }, result.dig(:obligations, 0, :counterexample, :input))

    # The missing history is found from the satisfiable source path even when
    # the caller supplies no examples; a concrete Prism replay is still kept.
    result = compare(left, right, inputs: [])
    assert_equal 'REFUTED', result[:status], result.inspect
    assert_equal true, result.dig(:obligations, 0, :counterexample, :mismatch)
    assert_equal 'independent Prism replay', result.dig(:obligations, 0, :counterexample, :witness_source)

    external_raise = "class Rule\n def self.left(x)\n mailer.send(x)\n x\n end\nend"
    raised = compare(external_raise, "class Rule\n def self.right(x)\n raise TypeError\n end\nend",
                     inputs: [{ 'x' => 1, 'responses' => { 'mailer.send' => { 'exception' => 'TypeError' } } }])
    assert_equal 'REFUTED', raised[:status]
    assert_equal 'TypeError', raised.dig(:obligations, 0, :counterexample, :left, :result, :exception)
  end

  def test_finite_response_alternatives_compare_possible_history_sets_in_both_directions
    lookup = "class Rule\n def self.left(x)\n mailer.lookup(x)\n end\nend"
    right = lookup.sub('left', 'right')
    alternatives = { 'mailer.lookup' => { 'one_of' => [{ 'value' => 3 }, { 'value' => 7 }] } }
    equal_sets = compare(lookup, right, inputs: [{ 'x' => 1, 'responses' => alternatives }])
    assert_equal 'TESTED', equal_sets[:status], equal_sets.inspect
    evidence = equal_sets.dig(:obligations, 0, :evidence)
    assert_equal 2, evidence[:left_history_count]
    assert_equal evidence[:left_history_count], evidence[:right_history_count]
    assert_empty evidence[:left_only]
    assert_empty evidence[:right_only]
    assert_equal 'both finite possible-history set inclusions and shared-response correlation checked', evidence[:history_relation]

    left_identity = "class Rule\n def self.left(x)\n mailer.lookup(x)\n end\nend"
    right_reversed = "class Rule\n def self.right(x)\n value = mailer.lookup(x)\n if value == 3\n 7\n else\n 3\n end\n end\nend"
    correlated = compare(left_identity, right_reversed, inputs: [{ 'x' => 1, 'responses' => alternatives }])
    assert_equal 'REFUTED', correlated[:status], correlated.inspect
    assert_equal true, correlated.dig(:obligations, 0, :counterexample, :shared_response_world_mismatch)
    # The two pooled outcome sets are {3, 7} on both sides, so only checking
    # pooled set equality would miss this common-response correlation failure.
    assert_empty correlated.dig(:obligations, 0, :evidence, :left_only)
    assert_empty correlated.dig(:obligations, 0, :evidence, :right_only)

    call = "class Rule\n def self.left(x)\n mailer.send(x)\n x\n end\nend"
    no_call = "class Rule\n def self.right(x)\n x\n end\nend"
    response_set = { 'mailer.send' => { 'one_of' => [{ 'value' => nil }, { 'exception' => 'TypeError' }] } }
    unequal_sets = compare(call, no_call, inputs: [{ 'x' => 1, 'responses' => response_set }])
    assert_equal 'REFUTED', unequal_sets[:status], unequal_sets.inspect
    counterexample = unequal_sets.dig(:obligations, 0, :counterexample)
    assert_equal true, counterexample[:mismatch]
    assert unequal_sets.dig(:obligations, 0, :evidence, :left_only).any? { |history| history.dig(:result, :exception) == 'TypeError' }
    refute_empty unequal_sets.dig(:obligations, 0, :evidence, :right_only)
  end

  def test_finite_response_world_limit_fails_closed
    source = "class Rule\n def self.left(x)\n mailer.lookup(x)\n end\nend"
    responses = { 'mailer.lookup' => { 'one_of' => [{ 'value' => 1 }, { 'value' => 2 }] } }
    8.times { |index| responses["unused#{index}.call"] = { 'one_of' => [{ 'value' => 1 }, { 'value' => 2 }] } }
    result = compare(source, source.sub('left', 'right'), inputs: [{ 'x' => 1, 'responses' => responses }])
    assert_equal 'UNKNOWN', result[:status]
    assert_includes result[:reason_codes], 'NONDETERMINISTIC_TRACE_BOUND'
  end

  def test_shared_initial_state_is_observed_and_missing_state_is_unknown
    left = "class Rule\n def self.left(x)\n @balance = @balance + x\n @balance\n end\nend"
    right = "class Rule\n def self.right(x)\n @balance = x + @balance\n @balance\n end\nend"
    equal = compare(left, right, inputs: [{ 'x' => 2, 'state' => { '@balance' => 10 } }])
    assert_equal 'TESTED', equal[:status], equal.inspect
    observed = equal.dig(:obligations, 0, :evidence, :observed).first
    assert_equal({ '@balance' => 12 }, observed.dig(:left, :state))
    assert_equal observed[:left], observed[:right]

    different = compare(left, right.sub('x + @balance', 'x + @balance + 1'),
                        inputs: [{ 'x' => 2, 'state' => { '@balance' => 10 } }])
    assert_equal 'REFUTED', different[:status]
    assert_equal 12, different.dig(:obligations, 0, :counterexample, :left, :state, '@balance')
    assert_equal 13, different.dig(:obligations, 0, :counterexample, :right, :state, '@balance')

    missing = compare("class Rule\n def self.left(x)\n @balance\n end\nend",
                      "class Rule\n def self.right(x)\n @balance\n end\nend")
    assert_equal 'UNKNOWN', missing[:status]
    assert_includes missing[:reason_codes], 'MISSING_EXTERNAL_OBSERVATION'
  end

  def test_unmodeled_internal_nondeterminism_stays_unknown
    random = "class Rule\n def self.left(x)\n rand\n end\nend"
    result = compare(random, random.sub('left', 'right'), inputs: [{ 'x' => 1 }])
    assert_equal 'UNKNOWN', result[:status]
    assert_includes result[:reason_codes], 'EFFECTFUL_EQUIV_UNSUPPORTED'

    conditional_local = "class Rule\n def self.left(x)\n if x > 0\n value = 1\n end\n value\n end\nend"
    missing_local = compare(conditional_local, conditional_local.sub('left', 'right'), inputs: [{ 'x' => -1 }])
    assert_equal 'UNKNOWN', missing_local[:status]
    assert_includes missing_local[:reason_codes], 'MISSING_LOCAL_OR_STATE_OBSERVATION'
  end

  def test_equivalent_branch_rewrite_is_proved_for_all_integer_inputs
    left = "class Rule\n def self.left(x)\n if x > 0\n mailer.ping(x)\n else\n mailer.ping(x)\n end\n x\n end\nend"
    right = "class Rule\n def self.right(x)\n mailer.ping(x)\n x\n end\nend"
    result = compare(left, right, inputs: (-2..2).map { |x| { 'x' => x } })
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal Digest::SHA256.hexdigest(left), result.dig(:source_digests, :left)
    assert_equal Digest::SHA256.hexdigest(right), result.dig(:source_digests, :right)
    assert result.dig(:obligations, 0, :evidence, :lean_valid)
    lean_source = result.dig(:obligations, 0, :evidence, :lean_source)
    assert_includes lean_source, 'inductive Observation where'
    assert_includes lean_source, '| call'
    assert_includes lean_source, 'theorem rubyvow_trace_equivalent'
    assert_includes lean_source, 'theorem rubyvow_left_paths_cover'
    assert_includes lean_source, 'theorem rubyvow_right_paths_cover'
    refute_includes lean_source, 'trace_structural : True'
    assert_equal 'complete deterministic path partitions; source-derived observation lists proved equal for every input',
                 result.dig(:obligations, 0, :evidence, :history_relation)
    result = compare(left, right, inputs: [])
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal 2, result.dig(:obligations, 0, :evidence, :path_pairs)
  end

  def test_call_arguments_and_state_writes_are_observable
    call_left = "class Rule\n def self.left(x)\n mailer.send(x)\n x\n end\nend"
    call_right = "class Rule\n def self.right(x)\n mailer.send(x + 1)\n x\n end\nend"
    assert_equal 'REFUTED', compare(call_left, call_right, inputs: [{ 'x' => 1 }])[:status]

    write_left = "class Rule\n def self.left(x)\n @balance = x\n x\n end\nend"
    write_right = "class Rule\n def self.right(x)\n @balance = x + 1\n x\n end\nend"
    assert_equal 'REFUTED', compare(write_left, write_right, inputs: [{ 'x' => 1 }])[:status]
  end

  def test_explicit_database_deltas_are_compared_with_shared_call_responses
    left = "class Rule\n def self.left(x)\n store.save(x)\n x\n end\nend"
    right = "class Rule\n def self.right(x)\n store.delete(x)\n x\n end\nend"
    shared_call = { 'value' => nil, 'db_changes' => [{ 'table' => 'items', 'key' => 1, 'after' => 'saved' }] }
    deleted_call = { 'value' => nil, 'db_changes' => [{ 'table' => 'items', 'key' => 1, 'before' => 'saved', 'after' => nil }] }
    same_source = "class Rule\n def self.right(x)\n store.save(x)\n x\n end\nend"
    same_delta = compare(left, same_source, inputs: [{ 'x' => 1, 'responses' => { 'store.save' => shared_call } }])
    assert_equal 'TESTED', same_delta[:status], same_delta.inspect
    same_observed = same_delta.dig(:obligations, 0, :evidence, :observed).first
    assert_includes same_observed[:left][:events], ['db_changes', 'store', 'save', shared_call['db_changes']]

    different = compare(left, right, inputs: [{ 'x' => 1, 'responses' => {
      'store.save' => shared_call, 'store.delete' => deleted_call
    } }])
    assert_equal 'REFUTED', different[:status], different.inspect
    observed = different.dig(:obligations, 0, :counterexample)
    assert_equal [1, 1], [observed.dig(:left, :result, :value), observed.dig(:right, :result, :value)]
    assert_includes observed.dig(:left, :events), ['db_changes', 'store', 'save', shared_call['db_changes']]
    assert_includes observed.dig(:right, :events), ['db_changes', 'store', 'delete', deleted_call['db_changes']]

    changed_source = "class Rule\n def self.right(x)\n store.save(x + 1)\n x\n end\nend"
    mismatch = compare(left, changed_source, inputs: [{ 'x' => 1, 'responses' => { 'store.save' => shared_call } }])
    assert_equal 'REFUTED', mismatch[:status], mismatch.inspect
    assert_equal ['call', 'store', 'save', [1]], mismatch.dig(:obligations, 0, :counterexample, :left, :events, 0)
    assert_includes mismatch.dig(:obligations, 0, :counterexample, :left, :events),
                    ['db_changes', 'store', 'save', shared_call['db_changes']]

    malformed = compare(left, right, inputs: [{ 'x' => 1, 'responses' => {
      'store.save' => { 'value' => nil, 'db_changes' => 'not-an-array' }
    } }])
    assert_equal 'UNKNOWN', malformed[:status], malformed.inspect
    assert_includes malformed[:reason_codes], 'MISSING_EXTERNAL_OBSERVATION'

    exception_source = "class Rule\n def self.left(x)\n store.save(x)\n end\nend"
    exception_right = "class Rule\n def self.right(x)\n store.save(x)\n end\nend"
    exception_with_delta = compare(exception_source, exception_right, inputs: [{ 'x' => 1, 'responses' => {
      'store.save' => { 'exception' => 'IOError', 'db_changes' => [{ 'table' => 'items', 'key' => 1, 'after' => 'written' }] }
    } }])
    assert_equal 'TESTED', exception_with_delta[:status], exception_with_delta.inspect
    exception_observed = exception_with_delta.dig(:obligations, 0, :evidence, :observed).first[:left]
    assert_equal 'IOError', exception_observed.dig(:result, :exception)
    assert_includes exception_observed[:events], ['db_changes', 'store', 'save', [{ 'table' => 'items', 'key' => 1, 'after' => 'written' }]]
  end

  def test_block_exception_and_nonlocal_return_are_separate_observable_exits
    yielded = "class Rule\n def self.left(x)\n yield x\n x\n end\nend"
    raised = "class Rule\n def self.right(x)\n raise TypeError\n end\nend"
    exception = compare(yielded, raised, inputs: [{ 'x' => 1, 'responses' => { 'yield' => { 'exception' => 'TypeError' } } }])
    assert_equal 'REFUTED', exception[:status]
    assert_equal 'TypeError', exception.dig(:obligations, 0, :counterexample, :left, :result, :exception)

    returned = compare(yielded, "class Rule\n def self.right(x)\n x\n end\nend",
                       inputs: [{ 'x' => 1, 'responses' => { 'yield' => { 'nonlocal_return' => 9 } } }])
    assert_equal 'REFUTED', returned[:status]
    assert_includes returned.dig(:obligations, 0, :counterexample, :left, :events), ['nonlocal_return', 9]

    broken = compare(yielded, "class Rule\n def self.right(x)\n x\n end\nend",
                     inputs: [{ 'x' => 1, 'responses' => { 'yield' => { 'nonlocal_break' => 8 } } }])
    assert_equal 'REFUTED', broken[:status]
    assert_includes broken.dig(:obligations, 0, :counterexample, :left, :events), ['nonlocal_break', 8]
  end

  def test_yield_without_block_outcome_model_is_unknown
    yielded = "class Rule\n def self.left(x)\n yield x\n x\n end\nend"
    result = compare(yielded, yielded.sub('left', 'right'), inputs: [{ 'x' => 1 }])
    assert_equal 'UNKNOWN', result[:status]
    assert_includes result[:reason_codes], 'MISSING_EXTERNAL_OBSERVATION'
  end

  def test_empty_fallback_and_unobserved_external_result_remain_unknown
    left = "class Rule\n def self.left(x)\n y = x + 1\n y\n end\nend"
    right = "class Rule\n def self.right(x)\n y = x + 1\n y\n end\nend"
    empty = compare(left, right, inputs: [])
    assert_equal 'UNKNOWN', empty[:status], empty.inspect
    assert_includes empty[:reason_codes], 'NO_REPLAY_INPUTS'

    lookup = "class Rule\n def self.left(x)\n mailer.lookup(x)\n end\nend"
    lookup_right = "class Rule\n def self.right(x)\n mailer.lookup(x)\n end\nend"
    missing = compare(lookup, lookup_right, inputs: [{ 'x' => 7 }])
    assert_equal 'UNKNOWN', missing[:status], missing.inspect
    assert_includes missing[:reason_codes], 'MISSING_EXTERNAL_OBSERVATION'

    unsupported = compare("class Rule\n def self.left(x)\n helper(x)\n end\nend",
                          "class Rule\n def self.right(x)\n helper(x)\n end\nend")
    assert_equal 'UNKNOWN', unsupported[:status], unsupported.inspect

    elsif_source = "class Rule\n def self.left(x)\n if x > 1\n 1\n elsif x > 0\n 2\n else\n 3\n end\n end\nend"
    elsif_result = compare(elsif_source, elsif_source.sub('left', 'right'), inputs: [{ 'x' => 1 }])
    assert_equal 'UNKNOWN', elsif_result[:status]
    assert_includes elsif_result[:reason_codes], 'EFFECTFUL_EQUIV_UNSUPPORTED'
  end
end
