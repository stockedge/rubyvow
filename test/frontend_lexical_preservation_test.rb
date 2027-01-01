# frozen_string_literal: true

require 'minitest/autorun'
require 'rubyvow/core'

class FrontendLexicalPreservationTest < Minitest::Test
  def test_extended_parser_ignores_literals_comments_and_end_data
    source = <<~'RBV'
      # rubyvow: 1
      quoted = "before
      type HiddenFromString = Integer
      after"
      pattern = %r{
        type HiddenFromRegexp = Integer
      }
      # type HiddenFromComment = Integer
      payloads = [<<~FIRST, <<~'SECOND']
        type HiddenFromFirstHeredoc = Integer
      FIRST
        verified def self.fake_from_second() -> Integer
          ensures result == 0
          0
        end
      SECOND
      class LexicalPreservationLive
        verified def self.answer() -> Integer
          ensures result == 42
          42
        end
      end
      __END__
      type HiddenFromEndData = Integer
      verified def self.fake_from_end() -> Integer
        ensures result == 0
        0
      end
    RBV

    result = RubyVow::Frontend::Source.new('lexical-preservation.rbv', source).parse

    assert_empty result.errors, result.errors.inspect
    assert_equal ['LexicalPreservationLive.answer'], result.methods.map { |method| method.fetch(:target) }
    assert_empty result.methods.first.fetch(:types).keys & %w[HiddenFromString HiddenFromRegexp
                                                              HiddenFromComment HiddenFromFirstHeredoc
                                                              HiddenFromEndData]
  end

  def test_same_line_contract_literals_keep_the_clause_and_method_body
    source = <<~'RBV'
      # rubyvow: 1
      class SameLineLiterals
        verified def self.message() -> String
          ensures result == "ok"
          "ok"
        end

        verified def self.flag() -> Bool
          ensures result == true || /enabled/.match?("enabled")
          true
        end
      end
    RBV

    result = RubyVow::Frontend::Source.new('same-line-literals.rbv', source).parse

    assert_empty result.errors, result.errors.inspect
    assert_equal ['SameLineLiterals.message', 'SameLineLiterals.flag'],
                 result.methods.map { |method| method.fetch(:target) }
    assert_equal 'result == "ok"', result.methods.first.fetch(:clauses).find { |clause| clause[:kind] == 'ensures' }.fetch(:text)
    assert_equal '"ok"', result.methods.first.fetch(:body)
    assert_includes result.methods.last.fetch(:clauses).find { |clause| clause[:kind] == 'ensures' }.fetch(:text), '/enabled/'
  end
end
