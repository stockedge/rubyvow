# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../lib/rubyvow/frontend/source'
require_relative '../../lib/rubyvow/analysis/override_checker'

class EffectRowOverrideTest < Minitest::Test
  def test_closed_source_rows_allow_narrower_and_equal_overrides_but_reject_widening
    base_rows = <<~ROWS
      needs Cache
      reads cache, clock
      writes counter
      fails Missing
    ROWS

    narrower = source_with(base_rows, "reads cache\n")
    assert_empty errors_for(narrower)

    equal = source_with(base_rows, base_rows)
    assert_empty errors_for(equal)

    wider = source_with(base_rows,
      "needs Cache, Disk\nreads cache, clock, disk\nwrites counter, log\nfails Missing, Invalid\n")
    codes = errors_for(wider).map { |error| error[:code] }
    assert_includes codes, 'OVERRIDE_EFFECT_EXPANSION'
    assert_includes codes, 'OVERRIDE_EXCEPTION_SET_EXPANDED'
    refute_includes codes, 'OVERRIDE_EFFECTS_UNVERIFIABLE'
  end

  def test_omitted_rows_are_empty_and_explicit_none_is_empty
    base = source_with("", "reads none\nneeds none\n")
    assert_empty errors_for(base)

    widened = source_with("", "reads cache\n")
    codes = errors_for(widened).map { |error| error[:code] }
    assert_includes codes, 'OVERRIDE_EFFECT_EXPANSION'
  end

  private

  def source_with(base_rows, child_rows)
    <<~RBV
      # rubyvow: 1.2
      exception Missing
      exception Invalid
      class Parent
        verified def copy(value: Integer) -> Integer
          #{indent(base_rows, 4)}#{indent("ensures result == value\n", 4)}          value
        end
      end
      class Child < Parent
        verified def copy(value: Integer) -> Integer
          #{indent(child_rows, 4)}#{indent("ensures result == value\n", 4)}          value
        end
      end
    RBV
  end

  def indent(text, spaces)
    text.lines.map { |line| (' ' * spaces) + line }.join
  end

  def errors_for(source)
    parsed = RubyVow::Frontend::Source.new('effect-row-override.rbv', source).parse
    assert_empty parsed.errors, parsed.errors.inspect
    RubyVow::Analysis::OverrideChecker.check(source, parsed.methods)
  end
end
