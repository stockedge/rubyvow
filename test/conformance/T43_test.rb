# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/runtime/result"
require "open3"
require "pathname"

class T43ResultOptionTest < Minitest::Test
  R = RubyVow::Runtime::Result
  ROOT = Pathname(__dir__).join("../..").realpath
  INTEGRATION = "test/integration/rv31_result_rails_integration_test.rb"

  def test_ok_some_none_and_err_keep_nil_false_and_error_distinct
    assert_nil R.unwrap!(R.attempt { nil })
    assert_equal false, R.unwrap!(R.attempt { false })
    assert_nil R.unwrap!(R::Ok.new(nil))
    assert_equal false, R.unwrap!(R::Ok.new(false))
    assert_instance_of R::Some, R::Some.new(nil)
    assert_instance_of R::Some, R::Some.new(false)
    assert_same R::None.instance, R::None.instance
    refute_equal R::Some.new(nil).class, R::None.instance.class
    error = ArgumentError.new("invalid")
    assert_same error, R::Err.new(error).error
  end

  def test_attempt_catches_only_selected_errors_and_unwrap_restores_failure
    child = Class.new(ArgumentError)
    captured = R.attempt(ArgumentError) { raise child, "selected" }
    assert_instance_of R::Err, captured
    assert_instance_of child, captured.error
    raised = assert_raises(child) { R.unwrap!(captured) }
    assert_same captured.error, raised
    assert_raises(RuntimeError) { R.attempt(ArgumentError) { raise "not selected" } }
    assert_raises(Interrupt) { R.attempt(StandardError) { raise Interrupt, "outside StandardError" } }
    assert_raises(ArgumentError) { R.attempt }
    assert_raises(ArgumentError) { R.attempt(ArgumentError) }
    assert_raises(ArgumentError) { R.unwrap!(R::Some.new(false)) }
    invalid_error = assert_raises(ArgumentError) { R.unwrap!(R::Err.new(:not_an_exception)) }
    assert_match(/cannot be unwrapped/, invalid_error.message)
    assert_raises(ArgumentError) { R.attempt(Exception) { raise "invalid catcher" } }
  end

  def test_fallback_runs_once_only_for_err_or_none
    count = 0
    assert_equal false, R.or_else(R::Some.new(false)) { count += 1; :fallback }
    assert_nil R.or_else(R::Some.new(nil)) { count += 1; :fallback }
    assert_equal false, R.or_else(R::Ok.new(false)) { count += 1; :fallback }
    assert_equal :handled, R.or_else(R::Err.new(:bad)) { |error| count += 1; error == :bad ? :handled : :wrong }
    assert_equal :missing, R.or_else(R::None.instance) { count += 1; :missing }
    assert_equal 2, count
    assert_raises(ArgumentError) { R.or_else(R::Err.new(:bad)) }
    assert_raises(ArgumentError) { R.or_else(R::None.instance) }
    fallback_error = RuntimeError.new("fallback failed")
    raised = assert_raises(RuntimeError) { R.or_else(R::Err.new(:bad)) { raise fallback_error } }
    assert_same fallback_error, raised
  end

  def test_discard_error_requires_a_useful_reason
    result = R::Err.new(:expected_error_value)
    assert_equal "handled by caller", R.discard_error(result, reason: "handled by caller")
    assert_raises(ArgumentError) { R.discard_error(result, reason: "  \t\n") }
    assert_raises(ArgumentError) { R.discard_error(R::Ok.new(1), reason: "ignored") }
  end

  def test_err_is_a_normal_transaction_result_but_unwrap_exception_rolls_back
    ruby = ENV["RUBYVOW_RUBY"]
    assert ruby && File.file?(ruby), "T43 requires RUBYVOW_RUBY with Rails/sqlite3 for rollback semantics"
    out, err, status = Open3.capture3(ruby, "-I", ROOT.join("lib").to_s, ROOT.join(INTEGRATION).to_s)
    assert status.success?, "#{INTEGRATION} failed:\n#{err}\n#{out}"
    assert_match(/1 runs, \d+ assertions, 0 failures, 0 errors, 0 skips/, out)
  end
end
