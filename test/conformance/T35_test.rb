# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../lib/rubyvow/core'

class T35KCorrespondenceTest < Minitest::Test
  K = RubyVow::Verification::KCorrespondence

  def test_conditionals_short_circuit_and_early_return_get_kernel_replayed_correspondence
    conditional = <<~RUBY
      class Rule
        def self.absolute(x)
          if x >= 0
            x
          else
            -x
          end
        end
      end
    RUBY
    result = K.new.check(conditional, target: 'Rule.absolute')
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert result[:obligations].first.dig(:evidence, :lean_valid)

    short_circuit = <<~RUBY
      class Rule
        def self.valid_range(x)
          x >= 0 && x < 10
        end
      end
    RUBY
    result = K.new.check(short_circuit, target: 'Rule.valid_range')
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert result[:obligations].first.dig(:evidence, :lean_valid)

    early_return = <<~RUBY
      class Rule
        def self.adjust(x)
          if x > 0
            return x
          end
          x - 1
        end
      end
    RUBY
    result = K.new.check(early_return, target: 'Rule.adjust')
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert result[:obligations].first.dig(:evidence, :lean_valid)
  end

  def test_nil_is_encoded_as_option_and_result_mutations_replay
    source = <<~RUBY
      class Rule
        def self.present?(x)
          x != nil
        end
      end
    RUBY
    result = K.new.check(source, target: 'Rule.present?', parameter_types: { 'x' => 'NilableInteger' })
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_includes result.dig(:obligations, 0, :evidence, :source_term), 'Option Int'
    assert_includes result.dig(:obligations, 0, :evidence, :source_term), 'decide'

    mutated = K.new.check(source, target: 'Rule.present?', parameter_types: { 'x' => 'NilableInteger' }, ir_override: 'true')
    assert_equal 'REFUTED', mutated[:status], mutated.inspect
    refute_nil mutated.dig(:obligations, 0, :counterexample)
  end

  def test_short_circuit_inversion_and_unsupported_calls_fail_closed
    source = <<~RUBY
      class Rule
        def self.valid_range(x)
          x >= 0 && x < 10
        end
      end
    RUBY
    mutant = K.new.check(source, target: 'Rule.valid_range', ir_override: '(x >= 0 || x < 10)')
    assert_equal 'REFUTED', mutant[:status]
    assert_equal(-3, mutant.dig(:obligations, 0, :counterexample, 'x'))

    call = "class Rule\n def self.call(x)\n helper(x)\n end\nend"
    unsupported = K.new.check(call, target: 'Rule.call')
    assert_equal 'UNKNOWN', unsupported[:status]
    assert_includes unsupported[:reason_codes], 'K_UNSUPPORTED'
  end

  def test_return_removal_gets_a_replayed_counterexample_and_exceptions_stay_out_of_scope
    source = <<~RUBY
      class Rule
        def self.adjust(x)
          if x > 0
            return x
          end
          x - 1
        end
      end
    RUBY
    removed = K.new.check(source, target: 'Rule.adjust', ir_override: 'x - 1')
    assert_equal 'REFUTED', removed[:status], removed.inspect
    assert_equal 1, removed.dig(:obligations, 0, :counterexample, 'x')

    exception_source = "class Rule\n def self.fail(x)\n raise TypeError\n end\nend"
    exception = K.new.check(exception_source, target: 'Rule.fail')
    assert_equal 'UNKNOWN', exception[:status], exception.inspect
    assert_includes exception.dig(:errors).map { |error| error[:code] }, 'K_UNSUPPORTED'
  end

  def test_k_value_and_exit_semantics_preservation_theorem_replays_in_lean
    path = File.expand_path('../../lean/RubyVow/KSemantics.lean', __dir__)
    source = File.read(path)
    result = RubyVow::Verification::Lean.new.check(source)
    assert result[:valid], result[:output]
    assert_includes result[:output], "'eval_preserved' depends on axioms:"
    assert_equal [], result[:used_axioms] - RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES.keys

    crlf = "import Std\r\nset_option autoImplicit false\r\ntheorem crlf_kernel_check : (1 : Int) = 1 := by rfl\r\n"
    crlf_result = RubyVow::Verification::Lean.new.check(crlf)
    assert crlf_result[:valid], crlf_result[:output]

    injected = source + "\naxiom unauthorized_exit : True\ntheorem uses_unauthorized_exit : True := by exact unauthorized_exit\n"
    rejected = RubyVow::Verification::Lean.new.check(injected)
    refute rejected[:valid]
    assert_match(/unapproved theorem axioms: unauthorized_exit/, rejected[:output])
  end

  def test_local_binding_is_source_lowered_and_a_body_only_mutation_has_a_replayed_witness
    source = <<~RUBY
      class Rule
        def self.bound(x)
          amount = x + 1
          amount * 2
        end
      end
    RUBY
    result = K.new.check(source, target: 'Rule.bound')
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert result.dig(:obligations, 0, :evidence, :lean_valid)

    mutant = K.new.check(source, target: 'Rule.bound', ir_override: '(x + 2) * 2')
    assert_equal 'REFUTED', mutant[:status], mutant.inspect
    assert_equal(-3, mutant.dig(:obligations, 0, :counterexample, 'x'))
    assert_equal(-4, mutant.dig(:obligations, 0, :counterexample, 'source_result'))
    assert_equal(-2, mutant.dig(:obligations, 0, :counterexample, 'ir_result'))
  end
end
