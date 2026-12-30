# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'

class T07ControlFlowBoundaryTest < Minitest::Test
  CASES = {
    'if' => ["if n > 0\n  n\nelse\n  0\nend", 'UNSUPPORTED_BODY'],
    'short circuit' => ['n > 0 && true', 'RETURN_TYPE_MISMATCH'],
    'nil' => ['nil', 'RETURN_TYPE_MISMATCH'],
    'false' => ['false', 'RETURN_TYPE_MISMATCH'],
    'early return' => ['return n', 'UNSUPPORTED_EXPRESSION'],
    'rescue' => ["begin\n n\nrescue RuntimeError\n 0\nend", 'UNSUPPORTED_BODY'],
    'ensure' => ["begin\n n\nensure\n n\nend", 'UNSUPPORTED_BODY']
  }.freeze

  def test_unmodeled_control_and_non_integer_values_are_explicitly_refused
    CASES.each do |label, (body, refusal)|
      report = check(body)
      refute_equal 'SMT_VALID', report[:status], "#{label} must not be promoted by the integer-expression checker"
      codes = report[:errors].map { |e| e[:code] } + report[:obligations].flat_map { |o| o[:reason_codes] }
      assert_includes codes, refusal, label
    end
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

  private

  def check(body)
    source = <<~RBV
      # rubyvow: 1
      class T07Boundary
        verified def self.value(n: Integer) -> Integer
          requires n >= 0
          ensures result == n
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
end
