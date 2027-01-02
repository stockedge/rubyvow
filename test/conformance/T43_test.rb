# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/runtime/result"
require "rubyvow/analysis/linear_resources"
require "rubyvow/analysis/source_effects"
require "rubyvow/runtime/linear_resources"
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

  def test_result_error_is_a_normal_value_until_unwrap_restores_fails
    effects = {
      "RubyVow::Runtime::Result.unwrap!" => { fails: ["StandardError"] },
      "RubyVow::Runtime::Result::Err.new" => { needs: [], reads: [], writes: [], fails: [] },
      "StandardError.new" => { needs: [], reads: [], writes: [], fails: [] }
    }
    returned_err = <<~RUBY
      class Worker
        def run
          RubyVow::Runtime::Result::Err.new(StandardError.new("returned"))
        end
      end
    RUBY
    normal = RubyVow::Analysis::SourceEffects.analyze(returned_err, target: "Worker#run",
      declared_effects: {}, external_effects: effects)
    assert_equal "TESTED", normal.fetch("status"), normal.inspect
    assert_empty normal.dig("observed_effects", "fails")

    unwrapped = <<~RUBY
      class Worker
        def run(result)
          RubyVow::Runtime::Result.unwrap!(result)
        end
      end
    RUBY
    missing_fails = RubyVow::Analysis::SourceEffects.analyze(unwrapped, target: "Worker#run",
      declared_effects: {}, external_effects: effects)
    assert_equal "REFUTED", missing_fails.fetch("status"), missing_fails.inspect
    assert_equal ["StandardError"], missing_fails.dig("observed_effects", "fails")
    assert_includes missing_fails.fetch("excess_effects"), "fails:StandardError"

    handled = unwrapped.sub("RubyVow::Runtime::Result.unwrap!(result)", <<~RUBY.strip)
      begin
        RubyVow::Runtime::Result.unwrap!(result)
      rescue StandardError
        nil
      end
    RUBY
    handled_report = RubyVow::Analysis::SourceEffects.analyze(handled, target: "Worker#run",
      declared_effects: {}, external_effects: effects)
    assert_equal "TESTED", handled_report.fetch("status"), handled_report.inspect
    assert_empty handled_report.dig("observed_effects", "fails")

    # Mutant: a narrower rescue must not erase the broader unwrap! failure.
    narrow_rescue = handled.sub("rescue StandardError", "rescue ArgumentError")
    mutant = RubyVow::Analysis::SourceEffects.analyze(narrow_rescue, target: "Worker#run",
      declared_effects: {}, external_effects: effects)
    assert_equal "REFUTED", mutant.fetch("status"), mutant.inspect
    assert_includes mutant.fetch("excess_effects"), "fails:StandardError"
  end

  def test_attempt_does_not_dispatch_through_overridden_exception_class_matchers
    selected = Class.new(StandardError)
    selected.define_singleton_method(:===) { |_exception| true }
    raised = selected.new("selected by ancestry")
    captured = R.attempt(selected) { raise raised }
    assert_instance_of R::Err, captured
    assert_same raised, captured.error
    assert_raises(Interrupt) { R.attempt(selected) { raise Interrupt, "outside declared hierarchy" } }
    assert_raises(RuntimeError) { R.attempt(selected) { raise "outside declared hierarchy" } }
    unrelated = Class.new(StandardError)
    unrelated.define_singleton_method(:equal?) { |other| other.equal?(selected) }
    assert_raises(unrelated) { R.attempt(selected) { raise unrelated, "spoofed ancestry identity" } }

    fake_class = Class.new(Object)
    fake_class.define_singleton_method(:<=) { |_other| true }
    fake_class.define_singleton_method(:equal?) { |other| other.equal?(StandardError) }
    assert_raises(ArgumentError) { R.attempt(fake_class) { :unreachable } }
    fake_value = Object.new
    fake_value.define_singleton_method(:is_a?) { |_type| true }
    fake_value.define_singleton_method(:<=) { |_other| true }
    assert_raises(ArgumentError) { R.attempt(fake_value) { :unreachable } }

    source = <<~RBV
      # rubyvow: 2.0
      verified def capture(error_class: Class) -> Result[Integer, StandardError]
        RubyVow::Runtime::Result.attempt(error_class) do
          raise Interrupt, "outside declared hierarchy"
        end
      end
    RBV
    report = RubyVow::Analysis::LinearResources.analyze_source(source, target: "capture")
    assert_equal "UNKNOWN", report.fetch("status"), report.inspect
    refute_equal "TESTED", report.fetch("status")
  end

  def test_attempt_wraps_a_normal_err_value_as_success_without_flattening
    inner = R::Err.new(:domain_failure)

    outer = R.attempt { inner }

    assert_instance_of R::Ok, outer
    assert_same inner, outer.value
    assert_same inner, R.unwrap!(outer)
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
    assert_equal "handled positionally", R.discard_error(result, "handled positionally")
    assert_raises(ArgumentError) { R.discard_error(result, reason: "  \t\n") }
    assert_raises(ArgumentError) { R.discard_error(result, "positional", reason: "keyword") }
    assert_raises(ArgumentError) { R.discard_error(R::Ok.new(1), reason: "ignored") }
  end

  def test_static_discard_accepts_ordinary_result_with_keyword_or_positional_reason
    source = <<~RBV
      # rubyvow: 2.0
      verified def discard(result: Result[Option[Integer], Hash[String, Integer]]) -> String
        RubyVow::Runtime::Result.discard_error(result, reason: "handled")
      end
    RBV
    report = RubyVow::Analysis::LinearResources.analyze_source(source, target: "discard")
    assert_equal "TESTED", report.fetch("status"), report.inspect
    error = R::Err.new(:expected_failure)
    assert_equal "handled", RubyVow::Runtime::LinearScope.new.execute_source(source,
      bindings: { result: error }, target: "discard")

    positional = source.sub('reason: "handled"', '"handled"')
    positional_report = RubyVow::Analysis::LinearResources.analyze_source(positional, target: "discard")
    assert_equal "TESTED", positional_report.fetch("status"), positional_report.inspect
    assert_equal "handled", RubyVow::Runtime::LinearScope.new.execute_source(positional,
      bindings: { result: error }, target: "discard")

    integer = <<~RBV
      # rubyvow: 2.0
      verified def discard(value: Integer) -> String
        discard_error(value, "ignored")
      end
    RBV
    integer_report = RubyVow::Analysis::LinearResources.analyze_source(integer, target: "discard")
    assert_equal "REFUTED", integer_report.fetch("status"), integer_report.inspect
    assert_includes integer_report.fetch("errors").map { |item| item.fetch("code") }, "LINEAR_DISCARD_ERROR"

    literal = integer.sub('discard_error(value, "ignored")', 'discard_error(123, "ignored")')
    literal_report = RubyVow::Analysis::LinearResources.analyze_source(literal, target: "discard")
    assert_equal "REFUTED", literal_report.fetch("status"), literal_report.inspect
    assert_includes literal_report.fetch("errors").map { |item| item.fetch("code") }, "LINEAR_DISCARD_ERROR"
  end

  def test_static_discard_rejects_direct_and_nested_result_linear_values
    direct = <<~RBV
      # rubyvow: 2.0
      verified def discard(handle: linear Handle) -> String
        RubyVow::Runtime::Result.discard_error(RubyVow::Runtime::Result::Err.new(handle), "ignored")
      end
    RBV
    direct_report = RubyVow::Analysis::LinearResources.analyze_source(direct, target: "discard")
    assert_equal "REFUTED", direct_report.fetch("status"), direct_report.inspect
    assert_includes direct_report.fetch("errors").map { |item| item.fetch("code") }, "LINEAR_DISCARD_ERROR"

    wrapped = <<~RBV
      # rubyvow: 2.0
      verified def discard(result: Result[Option[Integer], Hash[String, linear Handle]]) -> String
        RubyVow::Runtime::Result.discard_error(result, "ignored")
      end
    RBV
    wrapped_report = RubyVow::Analysis::LinearResources.analyze_source(wrapped, target: "discard")
    assert_equal "REFUTED", wrapped_report.fetch("status"), wrapped_report.inspect
    assert_includes wrapped_report.fetch("errors").map { |item| item.fetch("code") }, "LINEAR_DISCARD_ERROR"
  end

  def test_err_is_a_normal_transaction_result_but_unwrap_exception_rolls_back
    ruby = ENV["RUBYVOW_RUBY"]
    assert ruby && File.file?(ruby), "T43 requires RUBYVOW_RUBY with Rails/sqlite3 for rollback semantics"
    out, err, status = Open3.capture3(ruby, "-I", ROOT.join("lib").to_s, ROOT.join(INTEGRATION).to_s)
    assert status.success?, "#{INTEGRATION} failed:\n#{err}\n#{out}"
    assert_match(/1 runs, \d+ assertions, 0 failures, 0 errors, 0 skips/, out)
  end
end
