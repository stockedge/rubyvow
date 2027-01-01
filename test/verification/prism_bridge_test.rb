# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "rubyvow/core"
require_relative "../../lib/rubyvow/verification/prism_bridge"

class PrismBridgeTest < Minitest::Test
  Bridge = RubyVow::Verification::PrismBridge
  SOURCE = <<~RUBY
    class Account
      def self.add(n)
        n + 1
      end
    end
  RUBY

  ROWS = [
    { path: [], child_paths: [[0], [1]], ast_tag: "add", k_tag: "add", ir_tag: "add", output_tag: "add", payload: "+" },
    { path: [0], child_paths: [], ast_tag: "variable", k_tag: "variable", ir_tag: "variable", output_tag: "variable", payload: "n" },
    { path: [1], child_paths: [], ast_tag: "integer", k_tag: "integer", ir_tag: "integer", output_tag: "integer", payload: "1" }
  ].freeze
  SOURCE_ADD = [:expr, [:binary, "+", [:var, "n"], [:int, 1]]].freeze
  IR_ADD = [:expr, [:binary, "+", [:variable, "n"], [:integer, 1]]].freeze

  def test_reparses_both_artifacts_and_kernel_checks_all_node_rows
    result = bridge_check(
      source_ruby: SOURCE, generated_ruby: SOURCE, target: "Account.add", rows: ROWS,
      source_k_tree: SOURCE_ADD, reparsed_ir_tree: IR_ADD)
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
    assert_equal 3, result.fetch(:row_count)
    assert_equal false, result.fetch(:promotion_eligible)
  end

  def test_emitted_target_metadata_and_exact_artifact_bytes_are_bound
    target = { class_name: "Account", method_name: "add", singleton: true, parameters: ["n"] }
    result = bridge_check(
      source_ruby: SOURCE, emitted_ruby: SOURCE, emitted_target: target,
      translation_node_certificate: ROWS, source_k_tree: SOURCE_ADD, reparsed_ir_tree: IR_ADD)
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
    assert_equal Digest::SHA256.hexdigest(SOURCE), result.fetch(:source_ruby_digest)
    assert_equal Digest::SHA256.hexdigest(SOURCE), result.fetch(:emitted_ruby_digest)

    wrong_signature = target.merge(parameters: ["other"])
    rejected = bridge_check(
      source_ruby: SOURCE, emitted_ruby: SOURCE, emitted_target: wrong_signature,
      translation_node_certificate: ROWS, source_k_tree: SOURCE_ADD, reparsed_ir_tree: IR_ADD)
    assert_equal "REJECTED", rejected.fetch(:status)
    assert_equal "PRISM_TARGET_SIGNATURE_MISMATCH", rejected.dig(:errors, 0, :code)
  end

  def test_required_keyword_abi_binds_exact_labels_and_kind
    source = <<~RUBY
      class KeywordCase
        def self.add(left:, right:)
          left + right
        end
      end
    RUBY
    target = { class_name: 'KeywordCase', method_name: 'add', singleton: true,
      parameters: %w[left right], parameter_kind: 'keywords' }
    k = [:expr, [:binary, '+', [:var, 'left'], [:var, 'right']]]
    ir = [:expr, [:binary, '+', [:variable, 'left'], [:variable, 'right']]]
    types = { 'left' => 'Integer', 'right' => 'Integer' }
    selected = Bridge.selected_body(source, target)
    assert_equal %w[left right], selected.fetch(1)
    assert_equal 'keywords', selected.fetch(4)
    rows = Bridge.rows_for(selected, parameter_types: types)
    coverage = Bridge.coverage_certificate_for(source_ruby: source, emitted_ruby: source,
      target: target, rows: rows, parameter_types: types)
    source_rubyv = <<~RBV
      # rubyvow: 1
      class KeywordCase
        verified def self.add(left: Integer, right: Integer) -> Integer
          pure
          requires left >= 0
          ensures result == left + right
          left + right
        end
      end
    RBV
    typed_coverage = Bridge.coverage_certificate_for(source_ruby: source, emitted_ruby: source,
      target: target, rows: rows, source_rubyv: source_rubyv, parameter_types: types)
    refute_empty typed_coverage.fetch('metadata').fetch('source_contract').fetch('parameters')
    assert_raises(ArgumentError) do
      Bridge.coverage_certificate_for(source_ruby: source, emitted_ruby: source, target: target,
        rows: rows, source_rubyv: source_rubyv, parameter_types: { 'left' => 'Bool', 'right' => 'Integer' })
    end
    accepted = Bridge.check_artifacts(source_ruby: source, generated_ruby: source,
      emitted_target: target, translation_node_certificate: rows, source_k_tree: k,
      reparsed_ir_tree: ir, coverage_certificate: coverage, parameter_types: types)
    assert_equal 'KERNEL_CHECKED', accepted.fetch(:status), accepted.inspect

    wrong_labels = target.merge(parameters: %w[left other])
    rejected_labels = Bridge.check_artifacts(source_ruby: source, generated_ruby: source,
      emitted_target: wrong_labels, translation_node_certificate: rows, source_k_tree: k,
      reparsed_ir_tree: ir, coverage_certificate: coverage, parameter_types: types)
    assert_equal 'PRISM_TARGET_SIGNATURE_MISMATCH', rejected_labels.dig(:errors, 0, :code)

    wrong_kind = target.merge(parameter_kind: 'positional')
    rejected_kind = Bridge.check_artifacts(source_ruby: source, generated_ruby: source,
      emitted_target: wrong_kind, translation_node_certificate: rows, source_k_tree: k,
      reparsed_ir_tree: ir, coverage_certificate: coverage, parameter_types: types)
    assert_equal 'PRISM_TARGET_SIGNATURE_MISMATCH', rejected_kind.dig(:errors, 0, :code)
  end
  def test_changed_payload_or_output_tag_is_rejected_before_lean
    changed_payload = Marshal.load(Marshal.dump(ROWS))
    changed_payload[2][:payload] = "2"
    payload_result = bridge_check(
      source_ruby: SOURCE, generated_ruby: SOURCE, target: "Account.add", rows: changed_payload,
      source_k_tree: SOURCE_ADD, reparsed_ir_tree: IR_ADD)
    assert_equal "REJECTED", payload_result.fetch(:status)
    assert_equal "PRISM_NODE_CERTIFICATE_MISMATCH", payload_result.dig(:errors, 0, :code)

    wrong_tag = Marshal.load(Marshal.dump(ROWS))
    wrong_tag[0][:output_tag] = "subtract"
    tag_result = bridge_check(
      source_ruby: SOURCE, generated_ruby: SOURCE, target: "Account.add", rows: wrong_tag,
      source_k_tree: SOURCE_ADD, reparsed_ir_tree: IR_ADD)
    assert_equal "REJECTED", tag_result.fetch(:status)
  end

  def test_substituted_k_or_ir_tree_is_rejected_even_when_rows_match
    wrong_k = [:expr, [:binary, "-", [:var, "n"], [:int, 1]]]
    k_result = bridge_check(
      source_ruby: SOURCE, emitted_ruby: SOURCE, emitted_target: {
        class_name: "Account", method_name: "add", singleton: true, parameters: ["n"]
      }, translation_node_certificate: ROWS, source_k_tree: wrong_k, reparsed_ir_tree: IR_ADD)
    assert_equal "REJECTED", k_result.fetch(:status), k_result.inspect
    assert_equal "LEAN_BRIDGE_REJECTED", k_result.dig(:errors, 0, :code)

    wrong_ir = [:expr, [:binary, "-", [:variable, "n"], [:integer, 1]]]
    ir_result = bridge_check(
      source_ruby: SOURCE, emitted_ruby: SOURCE, emitted_target: {
        class_name: "Account", method_name: "add", singleton: true, parameters: ["n"]
      }, translation_node_certificate: ROWS, source_k_tree: SOURCE_ADD, reparsed_ir_tree: wrong_ir)
    assert_equal "REJECTED", ir_result.fetch(:status), ir_result.inspect
    assert_equal "LEAN_BRIDGE_REJECTED", ir_result.dig(:errors, 0, :code)
  end

  def test_independently_reparsed_generated_ast_mutation_is_rejected
    source = <<~RUBY
      class GeneratedAstCase
        def self.run(n)
          n + 1
        end
      end
    RUBY
    generated = source.sub("n + 1", "n + 2")
    refute_equal source, generated
    target = { class_name: "GeneratedAstCase", method_name: "run", singleton: true, parameters: ["n"] }
    rows = Bridge.rows_for(Bridge.selected_body(source, target))

    result = Bridge.check_artifacts(
      source_ruby: source, generated_ruby: generated, emitted_target: target,
      translation_node_certificate: rows,
      source_k_tree: [:expr, [:binary, "+", [:var, "n"], [:int, 1]]],
      reparsed_ir_tree: [:expr, [:binary, "+", [:variable, "n"], [:integer, 1]]])

    assert_equal "REJECTED", result.fetch(:status), result.inspect
    assert_equal "PRISM_RESULT_SUBSTITUTED", result.dig(:errors, 0, :code)
  end

  def test_missing_parent_child_or_duplicate_path_is_rejected
    broken = Marshal.load(Marshal.dump(ROWS))
    broken[0][:child_paths] = [[0], [2]]
    result = RubyVow::Verification::PrismBridge.check_rows(broken)
    assert_equal "REJECTED", result.fetch(:status)
    assert_equal "PRISM_NODE_CERTIFICATE_INVALID", result.dig(:errors, 0, :code)

    duplicate = Marshal.load(Marshal.dump(ROWS))
    duplicate[2][:path] = [0]
    duplicate[2][:child_paths] = []
    result = RubyVow::Verification::PrismBridge.check_rows(duplicate)
    assert_equal "REJECTED", result.fetch(:status)
    assert_equal "PRISM_NODE_CERTIFICATE_INVALID", result.dig(:errors, 0, :code)
  end

  def test_terminal_assignment_is_lowered_to_its_result_expression
    source = <<~RUBY
      class AssignCase
        def self.run(x)
          record = x + 1
        end
      end
    RUBY
    output = <<~RUBY
      class AssignCase
        def self.run(x)
          x + 1
        end
      end
    RUBY
    target = { class_name: "AssignCase", method_name: "run", singleton: true, parameters: ["x"] }
    rows = RubyVow::Verification::PrismBridge.rows_for(
      RubyVow::Verification::PrismBridge.selected_body(source, target))
    result = bridge_check(
      source_ruby: source, emitted_ruby: output, emitted_target: target,
      translation_node_certificate: rows,
      source_k_tree: [:expr, [:binary, "+", [:var, "x"], [:int, 1]]],
      reparsed_ir_tree: [:expr, [:binary, "+", [:variable, "x"], [:integer, 1]]])
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
  end

  def test_nonterminal_local_binding_is_bound_to_the_checked_k_and_ir_trees
    source = <<~RUBY
      class BindingCase
        def self.run(x)
          amount = x + 1
          amount * 2
        end
      end
    RUBY
    report = RubyVow::Verification::KCorrespondence.new.check(source, target: "BindingCase.run")
    assert_equal "CONDITIONAL", report.fetch(:status), report.inspect
    evidence = report.dig(:obligations, 0, :evidence)
    rows = evidence.fetch(:translation_node_certificate)
    assert_includes rows.map { |row| row.fetch("k_tag") }, "bind"
    result = bridge_check(
      source_ruby: evidence.fetch(:translation_source_ruby),
      emitted_ruby: evidence.fetch(:emitted_ruby), emitted_target: evidence.fetch(:emitted_target),
      translation_node_certificate: rows, source_k_tree: evidence.fetch(:source_k_tree),
      reparsed_ir_tree: evidence.fetch(:reparsed_ir_tree))
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
  end

  def test_early_return_is_replayed_as_a_branch_outcome
    source = <<~RUBY
      class ReturnCase
        def self.run(x)
          if x > 0
            return x
          end
          0
        end
      end
    RUBY
    output = <<~RUBY
      class ReturnCase
        def self.run(x)
          if x > 0
            x
          else
            0
          end
        end
      end
    RUBY
    target = { class_name: "ReturnCase", method_name: "run", singleton: true, parameters: ["x"] }
    rows = RubyVow::Verification::PrismBridge.rows_for(
      RubyVow::Verification::PrismBridge.selected_body(source, target))
    result = bridge_check(
      source_ruby: source, emitted_ruby: output, emitted_target: target,
      translation_node_certificate: rows,
      source_k_tree: [:ite, [:binary, ">", [:var, "x"], [:int, 0]], [:expr, [:var, "x"]], [:expr, [:int, 0]]],
      reparsed_ir_tree: [:ite, [:binary, ">", [:variable, "x"], [:integer, 0]], [:expr, [:variable, "x"]], [:expr, [:integer, 0]]])
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
  end

  def test_static_helper_is_inlined_with_a_fresh_typed_binding
    source = <<~RUBY
      class InlineCase
        def self.helper(value)
          value + 1
        end
        def self.run(x)
          helper(x) * 2
        end
      end
    RUBY
    report = RubyVow::Verification::KCorrespondence.new.check(source, target: "InlineCase.run")
    assert_equal "CONDITIONAL", report.fetch(:status), report.inspect
    evidence = report.dig(:obligations, 0, :evidence)
    target = evidence.fetch(:emitted_target)
    result = bridge_check(
      source_ruby: evidence.fetch(:translation_source_ruby),
      emitted_ruby: evidence.fetch(:emitted_ruby), emitted_target: target,
      translation_node_certificate: evidence.fetch(:translation_node_certificate),
      source_k_tree: evidence.fetch(:source_k_tree), reparsed_ir_tree: evidence.fetch(:reparsed_ir_tree))
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
  end

  def test_declared_static_raise_is_part_of_the_typed_tree
    source = <<~RUBY
      class DeclaredError < StandardError
      end
      class RaiseCase
        def self.run(x)
          raise DeclaredError
        end
      end
    RUBY
    target = { class_name: "RaiseCase", method_name: "run", singleton: true, parameters: ["x"] }
    rows = RubyVow::Verification::PrismBridge.rows_for(
      RubyVow::Verification::PrismBridge.selected_body(source, target), declared_exceptions: ["DeclaredError"])
    result = bridge_check(
      source_ruby: source, emitted_ruby: source, emitted_target: target,
      translation_node_certificate: rows, declared_exceptions: ["DeclaredError"],
      source_k_tree: [:expr, [:raise, "DeclaredError"]],
      reparsed_ir_tree: [:expr, [:raise, "DeclaredError"]])
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
  end

  def test_custom_exception_runtime_requires_canonical_standard_error_class_bytes
    source = <<~RUBY
      class DeclaredError < StandardError
      end
      class RaiseCase
        def self.run(x)
          raise DeclaredError
        end
      end
    RUBY
    assert Bridge.validate_exception_runtime!(source, source, ['DeclaredError'])

    altered = source.sub('class DeclaredError < StandardError', 'class DeclaredError < Exception')
    error = assert_raises(ArgumentError) do
      Bridge.validate_exception_runtime!(altered, source, ['DeclaredError'])
    end
    assert_match(/canonical exception runtime/, error.message)
  end

  def test_declared_data_record_projection_is_reconstructed_as_pair_and_projection
    source = <<~RUBY
      class RecordCase
        def self.project(x)
          Point.new(x, x + 1).right
        end
      end
    RUBY
    target = { class_name: "RecordCase", method_name: "project", singleton: true, parameters: ["x"] }
    declarations = { "Point" => %w[left right] }
    report = RubyVow::Verification::KCorrespondence.new.check(source, target: "RecordCase.project",
      record_declarations: declarations)
    assert_equal "CONDITIONAL", report.fetch(:status), report.inspect
    evidence = report.dig(:obligations, 0, :evidence)
    selected = RubyVow::Verification::PrismBridge.selected_body(evidence.fetch(:translation_source_ruby), target)
    rows = RubyVow::Verification::PrismBridge.rows_for(selected, record_declarations: declarations)
    result = bridge_check(
      source_ruby: evidence.fetch(:translation_source_ruby), emitted_ruby: evidence.fetch(:emitted_ruby), emitted_target: target,
      translation_node_certificate: rows, record_declarations: declarations,
      source_k_tree: evidence.fetch(:source_k_tree), reparsed_ir_tree: evidence.fetch(:reparsed_ir_tree))
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
  end

  def test_record_parameter_projection_uses_the_declared_ordered_record_shape
    source = <<~RUBY
      Point = Data.define(:left, :right)
      class RecordParameterCase
        def self.project(point)
          point.right
        end
      end
    RUBY
    target = { class_name: "RecordParameterCase", method_name: "project", singleton: true, parameters: ["point"] }
    declarations = { "Point" => %w[left right] }
    rows = RubyVow::Verification::PrismBridge.rows_for(
      RubyVow::Verification::PrismBridge.selected_body(source, target),
      record_declarations: declarations, parameter_types: { "point" => "Point" })
    result = bridge_check(
      source_ruby: source, emitted_ruby: source, emitted_target: target,
      translation_node_certificate: rows, record_declarations: declarations,
      parameter_types: { "point" => "Point" },
      source_k_tree: [:expr, [:field, "right", 1, [:var, "point"]]],
      reparsed_ir_tree: [:expr, [:field, "right", 1, [:variable, "point"]]])
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
  end

  def test_coverage_certificate_is_required_and_its_denominator_is_rederived
    target = { class_name: "Account", method_name: "add", singleton: true, parameters: ["n"] }
    raw = {
      source_ruby: SOURCE, emitted_ruby: SOURCE, emitted_target: target,
      translation_node_certificate: ROWS, source_k_tree: SOURCE_ADD, reparsed_ir_tree: IR_ADD
    }
    missing = Bridge.check_artifacts(**raw)
    assert_equal "REJECTED", missing.fetch(:status)
    assert_equal "K_COVERAGE_CERTIFICATE_MISSING", missing.dig(:errors, 0, :code)

    coverage = Bridge.coverage_certificate_for(source_ruby: SOURCE, emitted_ruby: SOURCE,
      target: target, rows: Bridge.normalize_rows(ROWS))
    coverage.delete("rows")
    missing_rows = Bridge.check_artifacts(**raw, coverage_certificate: coverage)
    assert_equal "REJECTED", missing_rows.fetch(:status)
    assert_equal "K_COVERAGE_CERTIFICATE_MISMATCH", missing_rows.dig(:errors, 0, :code)

    coverage = Bridge.coverage_certificate_for(source_ruby: SOURCE, emitted_ruby: SOURCE,
      target: target, rows: Bridge.normalize_rows(ROWS))
    coverage["source_prism_node_count"] += 1
    mutated = Bridge.check_artifacts(**raw, coverage_certificate: coverage)
    assert_equal "REJECTED", mutated.fetch(:status)
    assert_equal "K_COVERAGE_CERTIFICATE_MISMATCH", mutated.dig(:errors, 0, :code)
  end

  def test_bridge_uses_default_or_bounded_explicit_lean_timeout_without_trusting_report_fields
    target = { class_name: 'Account', method_name: 'add', singleton: true, parameters: ['n'] }
    rows = Bridge.normalize_rows(ROWS)
    coverage = Bridge.coverage_certificate_for(source_ruby: SOURCE, emitted_ruby: SOURCE,
      target: target, rows: rows)
    raw = {
      source_ruby: SOURCE, emitted_ruby: SOURCE, emitted_target: target,
      translation_node_certificate: ROWS, coverage_certificate: coverage,
      source_k_tree: SOURCE_ADD, reparsed_ir_tree: IR_ADD
    }

    lean_class = RubyVow::Verification::Lean
    original_check = lean_class.instance_method(:check)
    original_timeout = ENV['RUBYVOW_LEAN_TIMEOUT_SECONDS']
    observed = []
    lean_class.define_method(:check) do |_source, timeout_seconds: 90|
      observed << timeout_seconds
      { valid: true, output: 'stubbed Lean kernel result', used_axioms: [] }
    end
    begin
      ENV.delete('RUBYVOW_LEAN_TIMEOUT_SECONDS')
      default = Bridge.check_artifacts(**raw)
      assert_equal 'KERNEL_CHECKED', default.fetch(:status), default.inspect
      ENV['RUBYVOW_LEAN_TIMEOUT_SECONDS'] = '480'
      environment = Bridge.check_artifacts(**raw)
      assert_equal 'KERNEL_CHECKED', environment.fetch(:status), environment.inspect
      explicit = Bridge.check_artifacts(**raw, timeout_seconds: 300)
      assert_equal 'KERNEL_CHECKED', explicit.fetch(:status), explicit.inspect
      ENV['RUBYVOW_LEAN_TIMEOUT_SECONDS'] = 'invalid'
      invalid_environment = Bridge.check_artifacts(**raw)
      assert_equal 'REJECTED', invalid_environment.fetch(:status)
      assert_equal 'LEAN_TIMEOUT_INVALID', invalid_environment.dig(:errors, 0, :code)
      invalid = Bridge.check_artifacts(**raw, timeout_seconds: 601)
      assert_equal 'REJECTED', invalid.fetch(:status)
      assert_equal 'LEAN_TIMEOUT_INVALID', invalid.dig(:errors, 0, :code)
      assert_equal [90, 480, 300], observed
    ensure
      lean_class.define_method(:check, original_check)
      original_timeout.nil? ? ENV.delete('RUBYVOW_LEAN_TIMEOUT_SECONDS') : ENV['RUBYVOW_LEAN_TIMEOUT_SECONDS'] = original_timeout
    end
  end

  def test_source_rubyv_contract_metadata_is_bound_to_coverage_certificate
    source_rubyv = <<~RBV
      # rubyvow: 1
      class Account
        verified def self.add(n: Integer) -> Integer
          pure
          requires n >= 0
          ensures result == n + 1
          n + 1
        end
      end
    RBV
    target = { class_name: "Account", method_name: "add", singleton: true, parameters: ["n"] }
    rows = Bridge.normalize_rows(ROWS)
    coverage = Bridge.coverage_certificate_for(source_ruby: SOURCE, emitted_ruby: SOURCE, target: target,
      rows: rows, source_rubyv: source_rubyv, parameter_types: { "n" => "Integer" })
    raw = {
      source_ruby: SOURCE, emitted_ruby: SOURCE, emitted_target: target,
      translation_node_certificate: ROWS, source_k_tree: SOURCE_ADD, reparsed_ir_tree: IR_ADD,
      source_rubyv: source_rubyv, parameter_types: { "n" => "Integer" }, coverage_certificate: coverage
    }
    accepted = Bridge.check_artifacts(**raw)
    assert_equal "KERNEL_CHECKED", accepted.fetch(:status), accepted.inspect

    wrong_contract = source_rubyv.sub("requires n >= 0", "requires n > 0")
    mutated = Bridge.check_artifacts(**raw, source_rubyv: wrong_contract)
    assert_equal "REJECTED", mutated.fetch(:status)
    assert_equal "K_COVERAGE_CERTIFICATE_MISMATCH", mutated.dig(:errors, 0, :code)
  end

  private

  def bridge_check(**options)
    source = options.fetch(:source_ruby)
    emitted = options[:emitted_ruby] || options[:generated_ruby] || source
    target = options[:target] || options[:emitted_target]
    parameter_types = options[:parameter_types] || {}
    records = options[:record_declarations] || {}
    exceptions = options[:declared_exceptions] || []
    baseline_rows = Bridge.rows_for(Bridge.selected_body(source, target), record_declarations: records,
      declared_exceptions: exceptions, parameter_types: parameter_types)
    coverage = begin
      Bridge.coverage_certificate_for(source_ruby: source, emitted_ruby: emitted, target: target,
        rows: baseline_rows, source_rubyv: options[:source_rubyv], record_declarations: records,
        declared_exceptions: exceptions, parameter_types: parameter_types)
    rescue ArgumentError
      Bridge.coverage_certificate_for(source_ruby: source, emitted_ruby: source, target: target,
        rows: baseline_rows, source_rubyv: options[:source_rubyv], record_declarations: records,
        declared_exceptions: exceptions, parameter_types: parameter_types)
    end
    Bridge.check_artifacts(**options, coverage_certificate: options[:coverage_certificate] || coverage)
  end
end
