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

  def test_rv20_machine_declarations_are_source_derived_and_transition_mutations_fail
    source = <<~'RBV'
      # rubyvow: 1.2
      machine OrderFlow
        states Pending, Paid, Shipped, Cancelled
        initial Pending
        inputs authorized: Bool
        transition pay from Pending to Paid via Order#pay!
        transition ship from Paid to Shipped via Order#ship! when authorized
        transition cancel from Pending, Paid to Cancelled via Order#cancel!
        invariant !visited(Shipped) || !visited(Cancelled)
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('order-flow.rbv', source).parse
    assert_empty parsed.errors, parsed.errors.inspect
    assert_equal 1, parsed.machines.length
    machine = parsed.machines.first
    assert_equal 'OrderFlow', machine.fetch(:name)
    assert_equal %w[Pending Paid Shipped Cancelled], machine.fetch(:states)
    assert_equal 'Pending', machine.fetch(:initial)
    assert_equal %w[pay ship cancel], machine.fetch(:transitions).map { |item| item.fetch(:event) }
    assert_equal 'authorized', machine.fetch(:transitions)[1].fetch(:guard)
    assert_equal ['!visited(Shipped) || !visited(Cancelled)'], machine.fetch(:invariants)

    unknown_target = source.sub('to Shipped via', 'to Archived via')
    rejected = RubyVow::Frontend::Source.new('order-flow-mutant.rbv', unknown_target).parse
    assert_empty rejected.machines
    assert_includes rejected.errors.map { |item| item.fetch(:code) }, 'STATE_MACHINE_TRANSITION_STATE_UNKNOWN'

    duplicate_event = source.sub('transition ship', 'transition pay')
    duplicate = RubyVow::Frontend::Source.new('order-flow-duplicate.rbv', duplicate_event).parse
    assert_empty duplicate.machines
    assert_includes duplicate.errors.map { |item| item.fetch(:code) }, 'STATE_MACHINE_EVENT_DUPLICATE'
  end
end
