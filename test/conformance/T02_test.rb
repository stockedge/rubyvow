# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require 'stringio'
require 'json'
require_relative '../../lib/rubyvow/core'
require_relative '../../lib/rubyvow/cli'

class T02InputRejectionTest < Minitest::Test
  def call_cli(source, ext: '.rbv')
    Dir.mktmpdir('rubyvow-t02') do |dir|
      path = File.join(dir, "bad#{ext}")
      File.write(path, source)
      output = StringIO.new
      old = $stdout
      $stdout = output
      code = RubyVow::CLI.run(['check', path, '--format', 'json'])
      return [code, JSON.parse(output.string)]
    ensure
      $stdout = old
    end
  end

  def test_duplicate_contract_target_is_an_input_error
    text = <<~RBV
      # rubyvow: 1
      class T02Duplicate
        verified def self.value(x: Integer) -> Integer
          ensures result == x
          x
        end
        verified def self.value(x: Integer) -> Integer
          ensures result == x
          x
        end
      end
    RBV
    code, report = call_cli(text)
    assert_equal 2, code
    assert_equal 'ERROR', report['status']
    assert_includes report['reason_codes'], 'DUPLICATE_TARGET'
    assert_match(/bad\.rbv\z/, report.dig('errors', 0, 'file'))
    assert_kind_of Integer, report.dig('errors', 0, 'line')
    assert_operator report.dig('errors', 0, 'line'), :>, 0
  end

  def test_orphan_comment_contract_has_file_and_line
    text = "# @vow verified (x: Integer) -> Integer\n# @ensures result == x\n"
    code, report = call_cli(text, ext: '.rb')
    assert_equal 2, code
    assert_includes report['reason_codes'], 'ORPHAN_ANNOTATION'
    assert_equal 1, report.dig('errors', 0, 'line')
    assert_equal 1, report.dig('errors', 0, 'line')
  end

  def test_misspelled_ensures_is_not_silently_ignored
    text = <<~RBV
      # rubyvow: 1
      class T02Typo
        verified def self.value(x: Integer) -> Integer
          ensuers result == x
          x
        end
      end
    RBV
    code, report = call_cli(text)
    assert_equal 2, code
    assert_includes report['reason_codes'], 'UNKNOWN_CLAUSE'
    assert_equal 4, report.dig('errors', 0, 'line')
    assert_match(/bad\.rbv\z/, report.dig('errors', 0, 'file'))
  end
end
