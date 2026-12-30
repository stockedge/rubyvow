# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "rubyvow/core"
require_relative "../../lib/rubyvow/verification/prism_bridge"

class PrismBridgeTest < Minitest::Test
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

  def test_reparses_both_artifacts_and_kernel_checks_all_node_rows
    result = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: SOURCE, generated_ruby: SOURCE, target: "Account.add", rows: ROWS)
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
    assert_equal 3, result.fetch(:row_count)
    assert_equal false, result.fetch(:promotion_eligible)
  end

  def test_emitted_target_metadata_and_exact_artifact_bytes_are_bound
    target = { class_name: "Account", method_name: "add", singleton: true, parameters: ["n"] }
    result = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: SOURCE, emitted_ruby: SOURCE, emitted_target: target,
      translation_node_certificate: ROWS)
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
    assert_equal Digest::SHA256.hexdigest(SOURCE), result.fetch(:source_ruby_digest)
    assert_equal Digest::SHA256.hexdigest(SOURCE), result.fetch(:emitted_ruby_digest)

    wrong_signature = target.merge(parameters: ["other"])
    rejected = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: SOURCE, emitted_ruby: SOURCE, emitted_target: wrong_signature,
      translation_node_certificate: ROWS)
    assert_equal "REJECTED", rejected.fetch(:status)
    assert_equal "PRISM_TARGET_SIGNATURE_MISMATCH", rejected.dig(:errors, 0, :code)
  end

  def test_changed_payload_or_output_tag_is_rejected_before_lean
    changed_payload = Marshal.load(Marshal.dump(ROWS))
    changed_payload[2][:payload] = "2"
    payload_result = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: SOURCE, generated_ruby: SOURCE, target: "Account.add", rows: changed_payload)
    assert_equal "REJECTED", payload_result.fetch(:status)
    assert_equal "PRISM_NODE_CERTIFICATE_MISMATCH", payload_result.dig(:errors, 0, :code)

    wrong_tag = Marshal.load(Marshal.dump(ROWS))
    wrong_tag[0][:output_tag] = "subtract"
    tag_result = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: SOURCE, generated_ruby: SOURCE, target: "Account.add", rows: wrong_tag)
    assert_equal "REJECTED", tag_result.fetch(:status)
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
    result = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: source, emitted_ruby: output, emitted_target: target,
      translation_node_certificate: rows)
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
    result = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: source, emitted_ruby: output, emitted_target: target,
      translation_node_certificate: rows)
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
    result = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: evidence.fetch(:translation_source_ruby),
      emitted_ruby: evidence.fetch(:emitted_ruby), emitted_target: target,
      translation_node_certificate: evidence.fetch(:translation_node_certificate))
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
  end

  def test_declared_static_raise_is_part_of_the_typed_tree
    source = <<~RUBY
      class RaiseCase
        def self.run(x)
          raise DeclaredError
        end
      end
    RUBY
    target = { class_name: "RaiseCase", method_name: "run", singleton: true, parameters: ["x"] }
    rows = RubyVow::Verification::PrismBridge.rows_for(
      RubyVow::Verification::PrismBridge.selected_body(source, target), declared_exceptions: ["DeclaredError"])
    result = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: source, emitted_ruby: source, emitted_target: target,
      translation_node_certificate: rows, declared_exceptions: ["DeclaredError"])
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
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
    result = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: evidence.fetch(:translation_source_ruby), emitted_ruby: evidence.fetch(:emitted_ruby), emitted_target: target,
      translation_node_certificate: rows, record_declarations: declarations)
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
    result = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: source, emitted_ruby: source, emitted_target: target,
      translation_node_certificate: rows, record_declarations: declarations,
      parameter_types: { "point" => "Point" })
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
  end
end
