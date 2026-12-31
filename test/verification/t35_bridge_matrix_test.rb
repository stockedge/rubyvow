# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../lib/rubyvow/core'
require_relative '../../lib/rubyvow/verification/prism_bridge'

class T35BridgeMatrixTest < Minitest::Test
  K = RubyVow::Verification::KCorrespondence
  Bridge = RubyVow::Verification::PrismBridge

  # Each entry goes through KCorrespondence first. The bridge therefore checks
  # the real source K tree and the IR tree recovered from the emitted artifact,
  # rather than hand-written trees that merely resemble the expected terms.
  CASES = [
    ['integer literal', 'def self.run(x)\n 42\nend', {}, {}],
    ['true literal', 'def self.run(x)\n true\nend', {}, {}],
    ['false literal', 'def self.run(x)\n false\nend', {}, {}],
    ['nil literal', 'def self.run(x)\n nil\nend', {}, {}],
    ['addition', 'def self.run(x)\n x + 1\nend', {}, {}],
    ['subtraction', 'def self.run(x)\n x - 1\nend', {}, {}],
    ['multiplication', 'def self.run(x)\n x * 2\nend', {}, {}],
    ['negation', 'def self.run(x)\n -x\nend', {}, {}],
    ['equality', 'def self.run(x)\n x == 1\nend', {}, {}],
    ['inequality', 'def self.run(x)\n x != nil\nend', { 'x' => 'NilableInteger' }, {}],
    ['less-than', 'def self.run(x)\n x < 10\nend', {}, {}],
    ['less-or-equal', 'def self.run(x)\n x <= 10\nend', {}, {}],
    ['greater-than', 'def self.run(x)\n x > 0\nend', {}, {}],
    ['greater-or-equal', 'def self.run(x)\n x >= 0\nend', {}, {}],
    ['boolean not', 'def self.run(x)\n !x\nend', { 'x' => 'Bool' }, {}],
    ['short-circuit and', 'def self.run(x, y)\n x && y\nend', { 'x' => 'Bool', 'y' => 'Bool' }, {}],
    ['short-circuit or', 'def self.run(x, y)\n x || y\nend', { 'x' => 'Bool', 'y' => 'Bool' }, {}],
    ['branch', 'def self.run(x)\n if x > 0\n x + 1\n else\n 0\n end\nend', {}, {}],
    ['nonterminal local binding', 'def self.run(x)\n value = x + 1\n value * 2\nend', {}, {}],
    ['early return', 'def self.run(x)\n if x > 0\n return x\n end\n x - 1\nend', {}, {}],
    ['static helper inlining', 'def self.helper(v)\n v + 1\nend\ndef self.run(x)\n helper(x) * 2\nend', {}, {}],
    ['record construction and projection', 'def self.run(x)\n Point.new(x, x + 1).right\nend', {}, { 'Point' => %w[left right] }],
    ['declared exception', 'def self.run(x)\n raise DeclaredError\nend', {}, :declared_exception]
  ].freeze

  def test_a_four_required_mutations_are_rejected_with_specific_reasons
    short_source = checked_case('def self.run(x, y)\n x && y\nend', parameter_types: { 'x' => 'Bool', 'y' => 'Bool' })
    short_output = replace_method_body(short_source.dig(:evidence, :emitted_ruby), 'x && y', 'x || y')
    assert_mutation_rejected('PRISM_SHORT_CIRCUIT_INVERTED', short_source, short_output,
      parameter_types: { 'x' => 'Bool', 'y' => 'Bool' })

    return_source = checked_case('def self.run(x)\n if x > 0\n return x\n end\n x - 1\nend')
    assert_mutation_rejected('PRISM_RETURN_OUTCOME_MISMATCH', return_source,
      rewrite_method_body(return_source.dig(:evidence, :emitted_ruby), 'x - 1'))

    result_source = checked_case('def self.run(x)\n x + 1\nend')
    assert_mutation_rejected('PRISM_RESULT_SUBSTITUTED', result_source,
      replace_method_body(result_source.dig(:evidence, :emitted_ruby), 'x + 1', 'x + 2'))

    raise_source = checked_case('def self.run(x)\n raise DeclaredError\nend', declared_exceptions: ['DeclaredError'])
    assert_mutation_rejected('PRISM_EXCEPTION_SWALLOWED', raise_source,
      replace_method_body(raise_source.dig(:evidence, :emitted_ruby), /raise\s*\(?\s*DeclaredError\s*\)?/, '0'),
      declared_exceptions: ['DeclaredError'])
  end

  def test_b_every_admitted_k_family_uses_real_report_terms_and_kernel_bridge
    CASES.each do |label, body, parameter_types, record_declarations|
      body = body.gsub('\\n', "\n")
      source = "class T35Bridge\n#{indent(body)}\nend\n"
      target = 'T35Bridge.run'
      options = { target: target, parameter_types: parameter_types }
      if record_declarations == :declared_exception
        options[:declared_exceptions] = ['DeclaredError']
      else
        options[:record_declarations] = record_declarations
      end

      report = K.new.check(source, **options)
      assert_equal 'CONDITIONAL', report[:status], "#{label}: #{report.inspect}"
      evidence = report.dig(:obligations, 0, :evidence)
      assert evidence, "#{label}: missing K evidence"
      assert evidence[:source_k_tree], "#{label}: missing source K tree"
      assert evidence[:reparsed_ir_tree], "#{label}: missing reparsed IR tree"
      assert evidence[:emitted_ruby], "#{label}: missing emitted bytes"

      result = replay(evidence, record_declarations: record_declarations == :declared_exception ? {} : record_declarations,
        declared_exceptions: record_declarations == :declared_exception ? ['DeclaredError'] : [],
        parameter_types: evidence.fetch(:parameter_types))
      assert_equal 'KERNEL_CHECKED', result[:status], "#{label}: #{result.inspect}"
    end
  end

  private

  def checked_case(body, parameter_types: {}, record_declarations: {}, declared_exceptions: [])
    body = body.gsub('\\n', "\n")
    source = "class T35BridgeMutation\n#{indent(body)}\nend\n"
    report = K.new.check(source, target: 'T35BridgeMutation.run', parameter_types: parameter_types,
      record_declarations: record_declarations, declared_exceptions: declared_exceptions)
    assert_equal 'CONDITIONAL', report[:status], report.inspect
    { source: source, evidence: report.dig(:obligations, 0, :evidence) }
  end

  def assert_mutation_rejected(reason, checked, emitted_ruby, parameter_types: {}, declared_exceptions: [])
    evidence = checked.fetch(:evidence)
    result = Bridge.check_artifacts(source_ruby: evidence.fetch(:translation_source_ruby), emitted_ruby: emitted_ruby,
      emitted_target: evidence.fetch(:emitted_target), translation_node_certificate: evidence.fetch(:translation_node_certificate),
      coverage_certificate: evidence.fetch(:translation_coverage_certificate), source_rubyv: evidence[:source_rubyv],
      source_k_tree: evidence.fetch(:source_k_tree), reparsed_ir_tree: evidence.fetch(:reparsed_ir_tree),
      record_declarations: evidence['record_declarations'] || {}, declared_exceptions: declared_exceptions,
      parameter_types: parameter_types)
    assert_equal 'REJECTED', result[:status], result.inspect
    assert_equal reason, result.dig(:errors, 0, :code), result.inspect
  end

  def replay(evidence, record_declarations:, declared_exceptions:, parameter_types:)
    Bridge.check_artifacts(source_ruby: evidence.fetch(:translation_source_ruby), emitted_ruby: evidence.fetch(:emitted_ruby),
      emitted_target: evidence.fetch(:emitted_target), translation_node_certificate: evidence.fetch(:translation_node_certificate),
      coverage_certificate: evidence.fetch(:translation_coverage_certificate), source_rubyv: evidence[:source_rubyv],
      source_k_tree: evidence.fetch(:source_k_tree), reparsed_ir_tree: evidence.fetch(:reparsed_ir_tree),
      record_declarations: record_declarations, declared_exceptions: declared_exceptions, parameter_types: parameter_types,
      timeout_seconds: RubyVow::DependencyClosure.trusted_lean_timeout(nil))
  end

  def replace_method_body(ruby, old, replacement)
    updated = ruby.sub(old, replacement)
    raise "mutation source did not match #{old.inspect}" if updated == ruby
    updated
  end

  def rewrite_method_body(ruby, body)
    lines = ruby.lines
    start = lines.index { |line| line.match?(/^\s*def self\.run\(/) }
    raise 'generated target method not found' unless start
    indent = lines.fetch(start)[/\A[ \t]*/]
    finish = ((start + 1)...lines.length).find do |index|
      lines[index].match?(/\A#{Regexp.escape(indent)}end[ \t]*\r?\n?\z/)
    end
    raise 'generated target method terminator not found' unless finish
    lines[(start + 1)...finish] = body.lines.map { |line| "#{indent}  #{line}" }
    lines.join
  end

  def indent(source)
    source.lines.map { |line| "  #{line}" }.join.rstrip
  end
end
