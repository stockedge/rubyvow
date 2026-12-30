# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/runtime/result"

class RuntimeResultTest < Minitest::Test
  R = RubyVow::Runtime::Result

  def test_ok_err_option_shapes_preserve_nil_and_false
    assert_instance_of R::Ok, R.attempt { nil }
    assert_nil R.unwrap!(R::Ok.new(nil))
    assert_equal false, R.unwrap!(R::Ok.new(false))
    assert_instance_of R::None, R::None.instance
    assert_instance_of R::Some, R::Some.new(nil)
  end

  def test_attempt_catches_only_selected_error_and_fallback_runs_once
    result = R.attempt(ArgumentError) { raise ArgumentError, "bad" }
    assert_equal "fallback", R.or_else(result) { |_error| "fallback" }
    assert_equal "fallback", R.or_else(R::None.instance) { "fallback" }
    assert_equal false, R.or_else(R::Some.new(false)) { flunk "Some must not evaluate fallback" }
    assert_raises(RuntimeError) { R.attempt(ArgumentError) { raise "not selected" } }
    assert_raises(ArgumentError) { R.unwrap!(result) }
    assert_equal "documented", R.discard_error(result, reason: "documented")
  end
end
