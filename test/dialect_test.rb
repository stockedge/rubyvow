# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../lib/rubyvow/build'
require_relative '../lib/rubyvow/frontend/source'

class DialectTest < Minitest::Test
  Source = RubyVow::Frontend::Source

  def parse(text)
    Source.new('input.rbv', text).parse
  end

  def test_accepts_cumulative_dialect_markers
    %w[1 1.1 1.2 2.0].each do |dialect|
      result = parse("# rubyvow: #{dialect}\nverified def self.call(x: Integer) -> Integer\n  ensures result == x\n  x\nend\n")
      assert_empty result.errors, dialect
      assert_equal dialect, Source.new('input.rbv', "# rubyvow: #{dialect}\n").tap(&:parse).dialect
    end
  end

  def test_later_syntax_requires_its_cumulative_dialect
    enum = "# rubyvow: 1\nenum Payment\n  Paid\nend\n"
    assert_equal 'RUBYVOW_DIALECT_REQUIRED', parse(enum).errors.first[:code]
    assert_empty parse(enum.sub('# rubyvow: 1', '# rubyvow: 1.1')).errors

    record = "# rubyvow: 1.1\nrecord Point(left: Integer, right: Integer)\n"
    assert_equal 'RUBYVOW_DIALECT_REQUIRED', parse(record).errors.first[:code]
    assert_empty parse(record.sub('# rubyvow: 1.1', '# rubyvow: 2.0')).errors

    transaction = "# rubyvow: 1\nverified def self.call(x: Integer) -> Integer\n  ensures result == x\n  ensures_commit result == x\n  x\nend\n"
    assert_equal 'RUBYVOW_DIALECT_REQUIRED', parse(transaction).errors.first[:code]
    assert_empty parse(transaction.sub('# rubyvow: 1', '# rubyvow: 1.2')).errors

    ownership = "# rubyvow: 1.1\nverified def self.take(value: owned Buffer) -> Unit\n  ensures result == nil\n  nil\nend\n"
    assert_equal 'RUBYVOW_DIALECT_REQUIRED', parse(ownership).errors.first[:code]
  end

  def test_unknown_marker_fails_closed_and_marker_can_follow_ruby_headers
    result = parse("# rubyvow: 9.9\nverified def self.call() -> Integer\n  1\nend\n")
    assert_equal 'RUBYVOW_DIALECT_UNSUPPORTED', result.errors.first[:code]

    source = "#!/usr/bin/env ruby\n# frozen_string_literal: true\n# rubyvow: 1.1\nenum State\n  Ready\nend\n"
    assert_empty parse(source).errors
  end

  def test_extension_words_in_strings_and_ordinary_method_bodies_are_not_dialect_features
    source = <<~RUBY
      # rubyvow: 1
      class Example
        def self.call
          "enum Payment; record Point(left: Integer)"
          invariant refresh_cache
        end
      end
    RUBY
    assert_empty parse(source).errors
  end

  def test_build_uses_same_dialect_gate
    Dir.mktmpdir do |dir|
      input = File.join(dir, 'later.rbv')
      output = File.join(dir, 'out')
      File.write(input, "# rubyvow: 1\nenum State\n  Ready\nend\n")
      error = assert_raises(ArgumentError) { RubyVow::Build.build(inputs: [input], output: output) }
      assert_match(/RUBYVOW_DIALECT_REQUIRED/, error.message)
      refute File.exist?(output)
    end
  end
end
