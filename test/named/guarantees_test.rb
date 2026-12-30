# frozen_string_literal: true

require "minitest/autorun"
require "tempfile"
require "rubyvow/core"
require_relative "suite_support"

class NamedGuaranteesTest < Minitest::Test
  include NamedSuiteSupport

  def test_progress_exception_and_external_exit_controls_replay
    run_conformance("T46_test.rb")
  end

  def test_no_raise_rejects_a_declared_exception_exit
    source = <<~RBV
      # rubyvow: 1
      class NamedGuarantees
        verified def self.reject(value: Integer) -> Integer
          no_raise
          ensures result == value
          raise ArgumentError
        end
      end
    RBV
    Tempfile.create(["named-guarantees", ".rbv"]) do |file|
      file.write(source)
      file.flush
      report = RubyVow::Core.check(file.path)
      assert_equal "ERROR", report[:status], report.inspect
      assert_includes report[:reason_codes], "NO_RAISE_VIOLATION"
    end
  end
end
