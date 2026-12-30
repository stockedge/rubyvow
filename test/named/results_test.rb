# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/runtime/result"
require_relative "suite_support"

class NamedResultsTest < Minitest::Test
  include NamedSuiteSupport

  def test_result_option_exception_and_rails_rollback_semantics
    run_conformance("T43_test.rb")
  end

  def test_invalid_catcher_does_not_capture_its_own_validation_error
    assert_raises(ArgumentError) { RubyVow::Runtime::Result.attempt(Exception) { :unreachable } }
  end
end
