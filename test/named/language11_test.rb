# frozen_string_literal: true

require "minitest/autorun"
require "tempfile"
require "rubyvow/core"
require_relative "suite_support"

class NamedLanguage11TypeTest < Minitest::Test
  include NamedSuiteSupport

  def test_nominal_refinement_and_nil_narrowing_controls_replay
    run_conformance("T22_test.rb")
  end

  def test_nullable_value_without_a_guard_is_rejected_at_the_source_boundary
    source = <<~RBV
      # rubyvow: 1
      class NamedLanguage11
        verified def self.increment(value: Integer?) -> Integer
          ensures result == value + 1
          value + 1
        end
      end
    RBV
    report = check_source(source)
    assert_equal "ERROR", report[:status], report.inspect
    assert_includes report[:reason_codes], "NULLABLE_NOT_NARROWED"
  end

  def test_nested_contract_and_return_branch_arithmetic_keep_nullable_unsafety
    nested_contract = <<~RBV
      # rubyvow: 1
      class NamedLanguage11Contract
        verified def self.increment(value: Integer?) -> Integer
          ensures result == (value + 1) * 2
          0
        end
      end
    RBV
    contract_report = check_source(nested_contract)
    assert_equal "ERROR", contract_report[:status], contract_report.inspect
    assert_includes contract_report[:reason_codes], "NULLABLE_NOT_NARROWED"

    return_branch = <<~RBV
      # rubyvow: 1
      class NamedLanguage11Branch
        verified def self.increment(value: Integer?) -> Integer
          ensures result >= 0
          value > 0 ? (value + 1) * 2 : 0
        end
      end
    RBV
    branch_report = check_source(return_branch)
    assert_equal "ERROR", branch_report[:status], branch_report.inspect
    assert_includes branch_report[:reason_codes], "NULLABLE_NOT_NARROWED"

    local_alias = <<~RBV
      # rubyvow: 1
      class NamedLanguage11Local
        verified def self.increment(value: Integer?) -> Integer
          ensures result >= 0
          adjusted = value + 1
          adjusted * 2
        end
      end
    RBV
    local_report = check_source(local_alias)
    assert_equal "ERROR", local_report[:status], local_report.inspect
    assert_includes local_report[:reason_codes], "NULLABLE_NOT_NARROWED"
  end

  def test_explicit_non_nil_precondition_narrows_before_nested_arithmetic
    source = <<~RBV
      # rubyvow: 1
      class NamedLanguage11Guarded
        verified def self.increment(value: Integer?) -> Integer
          requires value != nil
          ensures result == (value + 1) * 2
          (value + 1) * 2
        end
      end
    RBV
    report = check_source(source)
    assert_equal "SMT_VALID", report[:status], report.inspect
    assert_equal "SMT_VALID", report[:obligations].first[:status]
  end

  private

  def check_source(source)
    Tempfile.create(["named-language11", ".rbv"]) do |file|
      file.write(source)
      file.flush
      return RubyVow::Core.check(file.path)
    end
  end
end
