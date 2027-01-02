# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'
require_relative '../../lib/rubyvow/evidence_checker'

class T07ControlFlowBoundaryTest < Minitest::Test
  CASES = {
    'short circuit' => ['n > 0 && true', 'RETURN_TYPE_MISMATCH'],
    'nil' => ['nil', 'RETURN_TYPE_MISMATCH'],
    'false' => ['false', 'RETURN_TYPE_MISMATCH'],
    'rescue' => ["begin\n n\nrescue RuntimeError\n 0\nend", 'UNSUPPORTED_BODY'],
    'ensure' => ["begin\n n\nensure\n n\nend", 'UNSUPPORTED_BODY'],
    'multiple statements in a branch' => ["if n > 0\n n\n n + 1\nelse\n 0\nend", %w[UNSUPPORTED_BODY UNSUPPORTED_EXPRESSION]],
  }.freeze

  def test_unmodeled_control_and_non_integer_values_are_explicitly_refused
    CASES.each do |label, (body, refusal)|
      report = check(body)
      refute_equal 'SMT_VALID', report[:status], "#{label} must not be promoted by the integer-expression checker"
      codes = report[:errors].map { |e| e[:code] } + report[:obligations].flat_map { |o| o[:reason_codes] }
      assert_includes %w[UNKNOWN ERROR], report[:status], "#{label} must remain unresolved or be rejected at input"
      assert !(Array(refusal) & codes).empty?, "#{label}: #{codes.inspect}"
    end
  end

  def test_early_returns_nested_and_inline_conditionals_are_source_lowered
    early = check("if n >= 0\n  return n\nelse\n  return 0\nend", 'result >= 0')
    assert_equal 'SMT_VALID', early[:status], early.inspect

    nested = check("if n > 0\n  if n > 1\n    n\n  else\n    1\n  end\nelse\n  0\nend", 'result >= 0')
    assert_equal 'SMT_VALID', nested[:status], nested.inspect

    inline = check('if n > 0 then n else 0 end', 'result >= 0')
    assert_equal 'SMT_VALID', inline[:status], inline.inspect

    unless_body = check("unless n < 0\n  n\nelse\n  0\nend", 'result >= 0')
    assert_equal 'SMT_VALID', unless_body[:status], unless_body.inspect

    modifier = check("return n if n >= 0\nreturn 0", 'result >= 0')
    assert_equal 'SMT_VALID', modifier[:status], modifier.inspect

    modifier_unless = check("return n unless n < 0\nreturn 0", 'result >= 0')
    assert_equal 'SMT_VALID', modifier_unless[:status], modifier_unless.inspect

    rescued = check("begin\n  raise RuntimeError\nrescue RuntimeError\n  0\nend", 'result >= 0')
    assert_equal 'SMT_VALID', rescued[:status], rescued.inspect

    ensured = check("begin\n  n\nensure\n  0\nend", 'result >= 0')
    assert_equal 'SMT_VALID', ensured[:status], ensured.inspect
  end

  def test_early_return_and_nested_branch_mutants_replay_counterexamples
    early = check("if n > 0\n  return n\nelse\n  return -1\nend", 'result >= 0')
    assert_equal 'REFUTED', early[:status], early.inspect
    assert_equal(-1, early.dig(:obligations, 0, :counterexample, 'result'))

    nested = check("if n > 0\n  if n > 1\n    n\n  else\n    -1\n  end\nelse\n  0\nend", 'result >= 0')
    assert_equal 'REFUTED', nested[:status], nested.inspect
  end

  def test_missing_else_remains_a_typed_nil_path
    report = check("if n > 0\n  n\nend", 'result >= 0')
    refute_equal 'SMT_VALID', report[:status], report.inspect
    codes = report[:errors].map { |error| error[:code] } + report[:obligations].flat_map { |item| item[:reason_codes] }
    assert_includes codes, 'RETURN_TYPE_MISMATCH', report.inspect
  end

  def test_rescue_and_ensure_are_reported_as_unmodeled_control_flow
    ["begin\n n\nrescue RuntimeError\n 0\nend", "begin\n n\nensure\n n\nend"].each do |body|
      report = check(body)
      codes = report[:errors].map { |error| error[:code] } + report[:obligations].flat_map { |obligation| obligation[:reason_codes] }
      assert_includes codes, 'UNSUPPORTED_BODY', report.inspect
      refute_includes codes, 'UNSUPPORTED_EXPRESSION', report.inspect
      refute_equal 'SMT_VALID', report[:status], report.inspect
    end
  end

  def test_mismatched_rescue_and_effectful_ensure_are_not_promoted
    mismatched_rescue = check("begin\n  raise RuntimeError\nrescue ArgumentError\n  0\nend", 'result >= 0')
    refute_equal 'SMT_VALID', mismatched_rescue[:status], mismatched_rescue.inspect

    raising_ensure = check("begin\n  n\nensure\n  raise RuntimeError\nend", 'result >= 0')
    refute_equal 'SMT_VALID', raising_ensure[:status], raising_ensure.inspect
  end

  def test_isolated_replay_binds_structured_source_and_replays_real_mutants
    flunk 'T07 isolated replay requires RUBYVOW_Z3' unless ENV['RUBYVOW_Z3'] && File.file?(ENV['RUBYVOW_Z3'])

    valid, valid_replay = check_with_isolated_replay(
      "if n > 0\n  return n\nelse\n  return 0\nend", 'result >= 0'
    )
    assert_equal 'SMT_VALID', valid[:status], valid[:errors].inspect
    assert valid_replay[:valid], valid_replay.inspect
    assert_equal 'UNKNOWN', valid_replay[:decision], valid_replay.inspect

    rescued, rescued_replay = check_with_isolated_replay(
      "begin\n  raise RuntimeError\nrescue RuntimeError\n  0\nend", 'result >= 0'
    )
    assert_equal 'SMT_VALID', rescued[:status], rescued[:errors].inspect
    assert rescued_replay[:valid], rescued_replay.inspect

    ensured, ensured_replay = check_with_isolated_replay(
      "begin\n  n\nensure\n  0\nend", 'result >= 0'
    )
    assert_equal 'SMT_VALID', ensured[:status], ensured[:errors].inspect
    assert ensured_replay[:valid], ensured_replay.inspect

    mutant, mutant_replay = check_with_isolated_replay(
      "if n > 0\n  return n\nelse\n  return -1\nend", 'result >= 0'
    )
    assert_equal 'REFUTED', mutant[:status], mutant.inspect
    assert mutant_replay[:valid], mutant_replay.inspect
    assert_equal 'REFUTED', mutant_replay[:decision], mutant_replay.inspect
  end

  def test_supported_boolean_short_circuit_matches_cruby_without_evaluating_right_side
    ['false && missing', 'true || missing', 'false', 'true'].each do |expression|
      ir = RubyVow::IR::Expression.new(expression)
      assert_equal eval(expression), ir.evaluate({}), expression
    end
  end

  def test_nil_literal_matches_cruby_and_is_not_sent_to_integer_smt
    ir = RubyVow::IR::Expression.new('nil')
    assert_nil ir.evaluate({})
    assert_nil eval('nil')
    assert_raises(RubyVow::IR::ParseError) { ir.smt }
  end

  def test_single_if_else_expression_preserves_both_branches
    ir = RubyVow::IR::Expression.new("if n > 0\n  n\nelse\n  0\nend")
    assert_equal 3, ir.evaluate('n' => 3)
    assert_equal 0, ir.evaluate('n' => -1)
    assert_equal '(ite (> n 0) n 0)', ir.smt
    assert_equal '(if (n > 0) then n else 0)', ir.lean
    assert_equal :integer, ir.inferred_type(ir.tree, 'n' => :integer)
    post = RubyVow::IR::Expression.new("(if n > 0\n  n\nelse\n  0\nend) >= 0")
    assert_equal true, post.evaluate('n' => 0)
    assert_equal '(>= (ite (> n 0) n 0) 0)', post.smt
    assert_raises(RubyVow::IR::ParseError) do
      RubyVow::IR::Expression.new("\"if n > 0\nn\nelse\n0\nend\"")
    end
  end

  def test_inline_if_expression_matches_cruby_keyword_precedence
    expression = 'if n > 0 && n < 5 then n + 1 else 0 end'
    ir = RubyVow::IR::Expression.new(expression)
    [-1, 0, 1, 4, 5].each do |n|
      assert_equal eval(expression), ir.evaluate('n' => n), "n=#{n}"
    end
  end

  def test_ternary_precedence_nesting_predicate_ambiguity_and_malformed_forms
    expression = RubyVow::IR::Expression.new('a || b ? c + 1 : d')
    assert_equal 4, expression.evaluate('a' => false, 'b' => true, 'c' => 3, 'd' => 8)
    assert_equal 8, expression.evaluate('a' => false, 'b' => false, 'c' => 3, 'd' => 8)

    nested = RubyVow::IR::Expression.new('x > 0 ? (x > 2 ? 10 : 20) : 30')
    assert_equal 20, nested.evaluate('x' => 1)
    assert_equal 30, nested.evaluate('x' => -1)

    ['ready? ? 1 : 0', 'x ? y', 'x ? : z', 'x : y'].each do |source|
      assert_raises(RubyVow::IR::ParseError, source) { RubyVow::IR::Expression.new(source) }
    end
  end

  def test_invalid_ruby_ternary_source_is_rejected_by_prism
    source = <<~RUBY
      class Rule
        def self.absolute(x)
          x < 0 ? -x :
        end
      end
    RUBY
    assert_raises(RubyVow::IR::ParseError) do
      RubyVow::IR::RubyFlow.from_source(source, 'Rule.absolute')
    end
  end

  def test_ruby_flow_inlines_only_source_bound_pure_static_helpers
    source = <<~RUBY
      class PairMath
        def self.apply(x, __rubyvow_inline_1_left)
          PairMath.combine(x, __rubyvow_inline_1_left)
        end
        def self.combine(left, right)
          left - right
        end
      end
    RUBY
    flow = RubyVow::IR::RubyFlow.from_source(source, 'PairMath.apply')
    assert_equal 5, flow.evaluate('x' => 9, '__rubyvow_inline_1_left' => 4)

    verified = <<~RBV
      # rubyvow: 2.0
      class PairMath
        verified def self.apply(x: Integer, __rubyvow_inline_1_left: Integer) -> Integer
          pure
          requires x >= 0
          requires __rubyvow_inline_1_left >= 0
          ensures result == x - __rubyvow_inline_1_left
          PairMath.combine(x, __rubyvow_inline_1_left)
        end
        def self.combine(left, right)
          left - right
        end
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('helper.rbv', verified).parse
    assert_empty RubyVow::Analysis::CallPreconditions.new(methods: parsed.methods, source: verified,
      source_digest: 'a' * 64).run

    with_unresolved_branch = verified.sub('PairMath.combine(x, __rubyvow_inline_1_left)', <<~BODY.strip)
      if x > 0
        PairMath.combine(x, __rubyvow_inline_1_left)
      else
        unknown_effect(x)
      end
    BODY
    branch_methods = RubyVow::Frontend::Source.new('helper_branch.rbv', with_unresolved_branch).parse.methods
    branch_calls = RubyVow::Analysis::CallPreconditions.new(methods: branch_methods,
      source: with_unresolved_branch, source_digest: 'b' * 64).run
    assert_equal 2, branch_calls.length
    assert branch_calls.any? { |call| call.fetch(:id).include?(':PairMath.combine') }, branch_calls.inspect
    assert branch_calls.any? { |call| call.fetch(:id).include?('unknown_effect') }, branch_calls.inspect

    unsafe_bodies = [
      'self.combine(x, __rubyvow_inline_1_left)',
      'PairMath.combine(x, raise ArgumentError)',
      'PairMath.combine(x, __rubyvow_inline_1_left) { x }'
    ]
    unsafe_bodies.each do |body|
      candidate = source.sub('PairMath.combine(x, __rubyvow_inline_1_left)', body)
      assert_raises(RubyVow::IR::ParseError, body) do
        RubyVow::IR::RubyFlow.from_source(candidate, 'PairMath.apply')
      end
    end
    recursive = source.sub('left - right', 'PairMath.combine(left, right)')
    assert_raises(RubyVow::IR::ParseError) do
      RubyVow::IR::RubyFlow.from_source(recursive, 'PairMath.apply')
    end
  end

  def test_checker_proves_each_if_else_outcome_and_finds_bad_branch
    flunk 'T07 branch proof requires RUBYVOW_Z3' unless ENV['RUBYVOW_Z3'] && File.file?(ENV['RUBYVOW_Z3'])
    valid = check("if n > 0\n  n\nelse\n  0\nend", 'result >= 0')
    assert_equal 'SMT_VALID', valid[:status], valid.inspect

    invalid = check("if n > 0\n  n\nelse\n  -1\nend", 'result >= 0')
    assert_equal 'REFUTED', invalid[:status], invalid.inspect
    assert_equal(-1, invalid.dig(:obligations, 0, :counterexample, 'result'))
  end

  private

  def check(body, postcondition = 'result == n')
    source = <<~RBV
      # rubyvow: 1
      class T07Boundary
        verified def self.value(n: Integer) -> Integer
          requires n >= 0
          ensures #{postcondition}
          #{body.lines.map { |line| "    #{line}" }.join.rstrip}
        end
      end
    RBV
    Dir.mktmpdir('rubyvow-t07') do |dir|
      path = File.join(dir, 'boundary.rbv')
      File.write(path, source)
      RubyVow::Core.check(path)
    end
  end

  def check_with_isolated_replay(body, postcondition)
    source = <<~RBV
      # rubyvow: 1
      class T07Boundary
        verified def self.value(n: Integer) -> Integer
          requires n >= 0
          ensures #{postcondition}
          #{body.lines.map { |line| "    #{line}" }.join.rstrip}
        end
      end
    RBV
    Dir.mktmpdir('rubyvow-t07-replay') do |dir|
      path = File.join(dir, 'boundary.rbv')
      File.write(path, source)
      report = RubyVow::Core.check(path, backend: :smt)
      replay = RubyVow::EvidenceChecker.verify_isolated(path, report, timeout_seconds: 120)
      return [report, replay]
    end
  end
end
