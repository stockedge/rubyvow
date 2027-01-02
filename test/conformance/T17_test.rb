# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'

class T17SourceEquivalenceTest < Minitest::Test
  def setup
    flunk 'T17 requires a real Z3 executable; set RUBYVOW_Z3' unless ENV['RUBYVOW_Z3'] && File.file?(ENV['RUBYVOW_Z3'])
  end

  def paths(name)
    File.expand_path("T17_#{name}.rb", __dir__)
  end

  def test_early_return_rewrite_is_equivalent
    report = RubyVow::Core.equivalent(paths('original'), paths('rewritten'), target_a: 'T17Rule.original', target_b: 'T17Rule.rewritten')
    assert_equal 'SMT_VALID', report[:status], report.inspect
    obligation = report[:obligations].first
    assert_equal 'SMT_VALID', obligation[:status]
    assert_equal 'unsat', obligation.dig(:evidence, :z3).lines.last.strip
    assert_equal :unsat, RubyVow::Verification::Z3.new.check_unsat("(set-logic ALL)\n(declare-const x Int)\n(assert (not (= #{obligation.dig(:evidence, :left_smt)} #{obligation.dig(:evidence, :right_smt)})))")[:status]
    assert_includes obligation.dig(:evidence, :left_smt), 'ite'
    assert_includes obligation.dig(:evidence, :right_smt), 'ite'
  end

  def test_inverted_condition_has_a_source_replayed_counterexample
    report = RubyVow::Core.equivalent(paths('original'), paths('inverted'), target_a: 'T17Rule.original', target_b: 'T17Rule.inverted')
    assert_equal 'REFUTED', report[:status]
    cex = report.dig(:obligations, 0, :counterexample)
    refute_nil cex
    left = RubyVow::IR::RubyFlow.from_file(paths('original'), 'T17Rule.original')
    right = RubyVow::IR::RubyFlow.from_file(paths('inverted'), 'T17Rule.inverted')
    assert_equal cex['left_result'], left.evaluate('x' => cex['x'])
    assert_equal cex['right_result'], right.evaluate('x' => cex['x'])
    refute_equal cex['left_result'], cex['right_result']
    load paths('original')
    load paths('rewritten')
    load paths('inverted')
    assert_equal cex['left_result'], T17Rule.original(cex['x'])
    assert_equal cex['right_result'], T17Rule.inverted(cex['x'])
  end

  def test_equivalent_branch_rewrite_with_same_domain_is_accepted
    report = RubyVow::Core.equivalent(paths('original'), paths('rewritten'), target_a: 'T17Rule.original', target_b: 'T17Rule.rewritten')
    assert_equal 'SMT_VALID', report[:status]
    assert_equal 'same', report.dig(:obligations, 0, :evidence, :input_domain, :comparison)
  end

  def test_narrowed_precondition_is_reported_even_when_bodies_agree_on_overlap
    Dir.mktmpdir('rubyvow-t17-domain') do |dir|
      old_path = File.join(dir, 'old.rbv')
      new_path = File.join(dir, 'new.rbv')
      File.write(old_path, contracted_source('x >= 0'))
      File.write(new_path, contracted_source('x > 0'))
      report = RubyVow::Core.equivalent(old_path, new_path, target_a: 'DomainRule.value', target_b: 'DomainRule.value')
      assert_equal 'CONDITIONAL', report[:status], report.inspect
      assert_equal ['INPUT_DOMAIN_CHANGED'], report[:reason_codes]
      assert_equal 'narrowed', report.dig(:obligations, 0, :evidence, :input_domain, :comparison)
      assert_equal 'unsat', report.dig(:obligations, 0, :evidence, :z3).lines.last.strip
      assert_nil report.dig(:obligations, 0, :counterexample)
    end
  end

  def test_empty_common_domain_cannot_prove_equivalence
    Dir.mktmpdir('rubyvow-t17-empty-domain') do |dir|
      left_path = File.join(dir, 'left.rbv')
      right_path = File.join(dir, 'right.rbv')
      File.write(left_path, contracted_source('x > 0'))
      File.write(right_path, contracted_source('x < 0'))
      report = RubyVow::Core.equivalent(left_path, right_path, target_a: 'DomainRule.value', target_b: 'DomainRule.value')
      assert_equal 'UNKNOWN', report[:status]
      assert_includes report[:reason_codes], 'NO_COMMON_INPUT_DOMAIN'
    end
  end

  def test_implementation_return_reversal_is_reported_by_equiv_not_spec_diff
    Dir.mktmpdir('rubyvow-t17-return') do |dir|
      left_path = File.join(dir, 'left.rbv')
      right_path = File.join(dir, 'right.rbv')
      File.write(left_path, contracted_source('true', body: 'x'))
      File.write(right_path, contracted_source('true', body: '-x'))
      report = RubyVow::Core.equivalent(left_path, right_path, target_a: 'DomainRule.value', target_b: 'DomainRule.value')
      assert_equal 'REFUTED', report[:status], report.inspect
      cex = report.dig(:obligations, 0, :counterexample)
      refute_nil cex
      refute_equal cex.fetch('left_result'), cex.fetch('right_result')
    end
  end

  def test_parser_error_elsewhere_in_contract_input_prevents_equivalence
    Dir.mktmpdir('rubyvow-t17-malformed') do |dir|
      path = File.join(dir, 'malformed.rbv')
      File.write(path, contracted_source('true') + <<~RBV)
        verified def self.other(y: Mystery) -> Integer
          ensures result == y
          y
        end
      RBV
      report = RubyVow::Core.equivalent(path, path, target_a: 'DomainRule.value', target_b: 'DomainRule.value')
      assert_equal 'UNKNOWN', report[:status]
      assert_includes report[:reason_codes], 'EQUIVALENCE_UNSUPPORTED'
    end
  end

  def test_mismatched_parameter_names_or_types_fail_closed
    Dir.mktmpdir('rubyvow-t17-signatures') do |dir|
      left_path = File.join(dir, 'left.rbv')
      right_path = File.join(dir, 'right.rbv')
      File.write(left_path, contracted_source('true'))
      File.write(right_path, contracted_source('true', parameter: 'y'))
      name_mismatch = RubyVow::Core.equivalent(left_path, right_path, target_a: 'DomainRule.value', target_b: 'DomainRule.value')
      assert_equal 'UNKNOWN', name_mismatch[:status]

      File.write(right_path, contracted_source('true', type: 'Bool'))
      type_mismatch = RubyVow::Core.equivalent(left_path, right_path, target_a: 'DomainRule.value', target_b: 'DomainRule.value')
      assert_equal 'UNKNOWN', type_mismatch[:status]
      assert_includes type_mismatch[:reason_codes], 'EQUIVALENCE_UNSUPPORTED'
    end
  end

  def test_non_boolean_or_unknown_requires_fail_closed
    ['x + 1', 'missing > 0'].each do |requires|
      Dir.mktmpdir('rubyvow-t17-requires') do |dir|
        path = File.join(dir, 'bad-precondition.rbv')
        File.write(path, contracted_source(requires))
        report = RubyVow::Core.equivalent(path, path, target_a: 'DomainRule.value', target_b: 'DomainRule.value')
        assert_equal 'UNKNOWN', report[:status]
        assert_includes report[:reason_codes], 'EQUIVALENCE_UNSUPPORTED'
      end
    end
  end

  def test_declared_effects_are_not_erased_by_return_value_equivalence
    Dir.mktmpdir('rubyvow-t17-effectful') do |dir|
      left_path = File.join(dir, 'left.rbv')
      right_path = File.join(dir, 'right.rbv')
      File.write(left_path, contracted_source('true', body: 'x', extra_clause: 'writes none'))
      File.write(right_path, contracted_source('true', body: 'x', extra_clause: 'writes state'))
      report = RubyVow::Core.equivalent(left_path, right_path, target_a: 'DomainRule.value', target_b: 'DomainRule.value')
      assert_equal 'UNKNOWN', report[:status]
      assert_includes report[:reason_codes], 'EQUIVALENCE_UNSUPPORTED'
    end
  end

  def test_unknown_domain_solver_result_is_not_reported_as_changed
    z3_class = RubyVow::Verification::Z3
    lean_class = RubyVow::Verification::Lean
    original_z3 = z3_class.instance_method(:check_unsat)
    original_lean = lean_class.instance_method(:check)
    statuses = [:unknown, :unsat, :sat, :unsat]
    z3_class.define_method(:check_unsat) do |_script|
      status = statuses.shift
      { status: status, detail: "stubbed #{status}" }
    end
    lean_class.define_method(:check) { |_source| { valid: true, output: 'valid', used_axioms: [] } }
    report = RubyVow::Core.equivalent(paths('original'), paths('rewritten'), target_a: 'T17Rule.original', target_b: 'T17Rule.rewritten')
    assert_equal 'UNKNOWN', report[:status]
    assert_equal ['INPUT_DOMAIN_UNKNOWN'], report[:reason_codes]
    assert_equal 'unknown', report.dig(:obligations, 0, :evidence, :input_domain, :comparison)
  ensure
    z3_class.define_method(:check_unsat, original_z3) if original_z3
    lean_class.define_method(:check, original_lean) if original_lean
  end

  private

  def contracted_source(precondition, body: 'x', parameter: 'x', type: 'Integer', extra_clause: nil)
    extra = extra_clause ? "          #{extra_clause}\n" : ''
    <<~RBV
      # rubyvow: 1
      class DomainRule
        verified def self.value(#{parameter}: #{type}) -> Integer
          pure
          requires #{precondition}
      #{extra.rstrip}
          ensures result == x
          #{body}
        end
      end
    RBV
  end
end
