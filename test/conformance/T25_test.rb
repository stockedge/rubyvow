# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../lib/rubyvow/core'

class T25EnumExhaustivenessTest < Minitest::Test
  SOURCE = <<~RBV
    # rubyvow: 1.1
    enum Payment
      Pending
      Paid(amount: Integer)
      Failed(reason: String)
    end
  RBV

  def setup
    @payment = RubyVow::Frontend::Source.new('payments.rbv', SOURCE).parse.enums.fetch('Payment')
  end

  def test_construct_deconstruct_and_execute_every_payment_tag
    values = [@payment.construct('Pending'), @payment.construct('Paid', amount: 30), @payment.construct('Failed', reason: 'declined')]
    branches = %w[Pending Paid Failed].map { |tag| { tag: tag, body: ->(payload) { [tag, payload] } } }
    assert_equal %w[Pending Paid Failed], values.map(&:tag)
    assert_equal [30], values[1].payload.values
    assert_equal 'declined', values[2].payload.fetch('reason')
    assert values[2].payload.fetch('reason').frozen?
    values.each { |value| assert_equal value.tag, @payment.match(value, branches).first }
  end

  def test_guarded_only_duplicate_and_unknown_tag_cases_are_not_exhaustive
    guarded = @payment.analyze_match([{ tag: 'Pending', guarded: true }, { tag: 'Paid' }, { tag: 'Failed' }])
    refute guarded[:exhaustive]
    assert_equal ['Pending'], guarded[:missing]
    assert_equal ['Pending'], guarded[:guarded_only]

    duplicate = @payment.analyze_match(%w[Pending Paid Paid Failed].map { |tag| { tag: tag } })
    refute duplicate[:exhaustive]
    assert_equal ['Paid'], duplicate[:duplicate]

    unknown = @payment.analyze_match(%w[Pending Paid Failed Refunded].map { |tag| { tag: tag } })
    refute unknown[:exhaustive]
    assert_equal ['Refunded'], unknown[:unknown]
  end

  def test_prism_case_in_lowering_checks_coverage_guards_duplicates_and_payloads
    source = <<~RUBY
      case payment
      in Payment::Pending
        0
      in Payment::Paid(amount:)
        amount
      in Payment::Failed(reason:)
        0
      end
    RUBY
    lowered = @payment.analyze_match_source(source)
    assert lowered[:exhaustive]
    assert_equal %w[Pending Paid Failed], lowered[:branches].map { |branch| branch[:tag] }

    guarded = @payment.analyze_match_source(source.sub('in Payment::Pending', 'in Payment::Pending if allow'))
    refute guarded[:exhaustive]
    assert_equal ['Pending'], guarded.dig(:coverage, :guarded_only)

    duplicate = source.sub("in Payment::Failed(reason:)\n", "in Payment::Failed(reason:)\n        0\n      in Payment::Failed(reason:)\n")
    assert_equal ['Failed'], @payment.analyze_match_source(duplicate).dig(:coverage, :duplicate)
    bad_payload = source.sub('Payment::Paid(amount:)', 'Payment::Paid(unknown:)')
    assert_raises(ArgumentError) { @payment.analyze_match_source(bad_payload) }
  end

  def test_payload_boundary_and_tag_change_invalidate_old_values_and_coverage
    assert_raises(TypeError) { @payment.construct('Paid', amount: '30') }
    assert_raises(ArgumentError) { @payment.construct('Paid', amount: 30, extra: 1) }
    assert_raises(ArgumentError) { @payment.construct('Refunded') }

    old_value = @payment.construct('Pending')
    extended = RubyVow::Analysis::Enums.parse(SOURCE.sub("  Failed(reason: String)\n", "  Failed(reason: String)\n  Refunded(amount: Integer)\n")).fetch('Payment')
    assert_raises(TypeError) { extended.match(old_value, %w[Pending Paid Failed Refunded].map { |tag| { tag: tag, body: ->(_p) { tag } } }) }
    coverage = extended.analyze_match(%w[Pending Paid Failed].map { |tag| { tag: tag } })
    assert_equal ['Refunded'], coverage[:missing]
  end

  def test_constructor_and_variant_payloads_are_typed_and_transitively_immutable
    assert_raises(TypeError) { @payment.construct('Paid', amount: true) }
    assert_raises(TypeError) { @payment.construct('Failed', reason: 3) }
    assert_raises(ArgumentError) { @payment.construct('Paid', amount: 1, 'amount' => 2) }

    external = +'declined'
    value = @payment.construct('Failed', reason: external)
    external.replace('changed')
    assert_equal 'declined', value.payload.fetch('reason')
    assert value.payload.fetch('reason').frozen?
    assert value.payload.frozen?
    assert_raises(FrozenError) { @payment.variants.fetch('Paid').fetch('amount').replace('String') }
  end

  def test_pattern_must_use_this_enum_and_bind_the_complete_payload
    wrong_enum = <<~RUBY
      case payment
      in Other::Pending
        0
      in Payment::Paid(amount:)
        amount
      in Payment::Failed(reason:)
        0
      end
    RUBY
    assert_raises(ArgumentError) { @payment.analyze_match_source(wrong_enum) }

    missing_payload = <<~RUBY
      case payment
      in Payment::Pending
        0
      in Payment::Paid
        1
      in Payment::Failed(reason:)
        0
      end
    RUBY
    assert_raises(ArgumentError) { @payment.analyze_match_source(missing_payload) }

    unbound = <<~RUBY
      case payment
      in Payment::Pending
        0
      in Payment::Paid(amount: 30)
        30
      in Payment::Failed(reason:)
        0
      end
    RUBY
    assert_raises(ArgumentError) { @payment.analyze_match_source(unbound) }
  end

  def test_invalid_enum_source_is_reported_by_the_frontend
    parsed = RubyVow::Frontend::Source.new('bad.rbv', "# rubyvow: 1.1\nenum Payment\n  Paid(amount: Float)\nend\n").parse
    assert_includes parsed.errors.map { |error| error[:code] }, 'INVALID_ENUM'
    assert_empty parsed.enums
  end
end
