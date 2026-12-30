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
    assert_includes result[:output], "'erased_preserved' depends on axioms:"
    assert_includes result[:output], "'accepted_post_soundness' depends on axioms:"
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

  def test_static_nonrecursive_helper_is_inlined_into_independent_k_and_ir_terms
    source = <<~RUBY
      class Rule
        def self.plus_one(value)
          value + 1
        end
        def self.apply(x)
          plus_one(x) * 2
        end
      end
    RUBY
    result = K.new.check(source, target: 'Rule.apply')
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert result.dig(:obligations, 0, :evidence, :lean_valid)
    assert_includes result.dig(:obligations, 0, :evidence, :lean_source), 'KExpr.bind "value"'
    assert_includes result.dig(:obligations, 0, :evidence, :lean_source), 'IRExpr.bind "value"'
    assert_includes result.dig(:obligations, 0, :evidence, :lean_source), 'evalRuby'
    assert_equal true, result.dig(:obligations, 0, :evidence, :emitted_ruby_reparsed)

    recursive = <<~RUBY
      class Rule
        def self.loop(x)
          loop(x)
        end
        def self.apply(x)
          loop(x)
        end
      end
    RUBY
    rejected = K.new.check(recursive, target: 'Rule.apply')
    assert_equal 'UNKNOWN', rejected[:status]
    assert_includes rejected[:reason_codes], 'K_UNSUPPORTED'
  end

  def test_pair_record_fields_and_declared_exception_exit_replay
    record = <<~RUBY
      class Rule
        def self.project(x)
          Point.new(x, x + 1, x + 2).right
        end
      end
    RUBY
    declarations = { 'Point' => %w[left middle right] }
    record_result = K.new.check(record, target: 'Rule.project', record_declarations: declarations)
    assert_equal 'CONDITIONAL', record_result[:status], record_result.inspect
    assert record_result.dig(:obligations, 0, :evidence, :lean_valid)
    record_mutant = K.new.check(record, target: 'Rule.project', record_declarations: declarations, ir_override: 'Point.new(x, x + 1, x + 2).left')
    assert_equal 'UNKNOWN', record_mutant[:status], record_mutant.inspect
    refute record_mutant.dig(:obligations, 0, :evidence, :lean_valid)
    undeclared_record = K.new.check(record, target: 'Rule.project')
    assert_equal 'UNKNOWN', undeclared_record[:status]
    assert_includes undeclared_record[:reason_codes], 'K_UNSUPPORTED'
    unknown_field_source = record.sub('.right', '.depth')
    unknown_field = K.new.check(unknown_field_source, target: 'Rule.project', record_declarations: declarations)
    assert_equal 'UNKNOWN', unknown_field[:status]
    assert_includes unknown_field[:reason_codes], 'K_UNSUPPORTED'

    exception = <<~RUBY
      class Rule
        def self.fail_now(x)
          raise TypeError
        end
      end
    RUBY
    exception_result = K.new.check(exception, target: 'Rule.fail_now', declared_exceptions: ['TypeError'])
    assert_equal 'CONDITIONAL', exception_result[:status], exception_result.inspect
    assert exception_result.dig(:obligations, 0, :evidence, :lean_valid)
    exception_mutant = K.new.check(exception, target: 'Rule.fail_now', declared_exceptions: %w[TypeError ArgumentError], ir_override: 'raise ArgumentError')
    assert_equal 'UNKNOWN', exception_mutant[:status]
    refute exception_mutant.dig(:obligations, 0, :evidence, :lean_valid)

    undeclared = K.new.check(exception, target: 'Rule.fail_now')
    assert_equal 'UNKNOWN', undeclared[:status]
    assert_includes undeclared[:reason_codes], 'K_UNSUPPORTED'
  end

  def test_frontend_bound_record_and_exception_declarations_drive_k_lowering
    source = <<~RBV
      record Point(left: Integer, middle: Integer, right: Integer)
      exception RejectionError
      class Rule
        verified def self.bump(value: Integer) -> Integer
          ensures result == value + 1
          value + 1
        end
        verified def self.project(x: Integer) -> Integer
          ensures result == x + 2
          Point.new(x, x + 1, bump(x) + 1).right
        end
        verified def self.fail_now(x: Integer) -> Integer
          fails RejectionError
          ensures_on RejectionError, true
          raise RejectionError
        end
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('fixture.rbv', source).parse
    assert_empty parsed.errors
    assert_equal %w[left middle right], parsed.records.fetch('Point').map { |field| field.fetch(:name) }
    assert_equal %w[Integer Integer Integer], parsed.records.fetch('Point').map { |field| field.fetch(:type) }
    assert_equal ['RejectionError'], parsed.exceptions.keys

    projected = K.new.check_frontend(source, target: 'Rule.project')
    assert_equal 'CONDITIONAL', projected[:status], projected.inspect
    assert_equal %w[left middle right], projected.dig(:frontend_declarations, :records, 'Point').map { |field| field.fetch(:name) }
    assert projected.dig(:obligations, 0, :evidence, :emitted_ruby_reparsed)
    assert_equal projected.dig(:obligations, 0, :evidence, :ir_term),
                 projected.dig(:obligations, 0, :evidence, :reparsed_ir_term)
    assert_equal Digest::SHA256.hexdigest(projected.dig(:obligations, 0, :evidence, :emitted_ruby)),
                 projected.dig(:obligations, 0, :evidence, :emitted_ruby_digest)
    assert_equal Digest::SHA256.hexdigest(JSON.generate(projected.dig(:obligations, 0, :evidence, :reparsed_ir_tree))),
                 projected.dig(:obligations, 0, :evidence, :reparsed_ir_digest)

    raised = K.new.check_frontend(source, target: 'Rule.fail_now')
    assert_equal 'CONDITIONAL', raised[:status], raised.inspect
    assert_equal ['RejectionError'], raised.dig(:frontend_declarations, :exceptions)

    undeclared = source.sub(/^exception RejectionError\n/, '')
    rejected = K.new.check_frontend(undeclared, target: 'Rule.fail_now')
    assert_equal 'UNKNOWN', rejected[:status]
    assert_includes rejected.dig(:errors).map { |error| error[:code] }, 'FRONTEND_UNDECLARED_EXCEPTION'

    raise_mismatch = source.sub('raise RejectionError', 'raise ArgumentError')
    rejected_raise = K.new.check_frontend(raise_mismatch, target: 'Rule.fail_now')
    assert_equal 'UNKNOWN', rejected_raise[:status]
    assert_includes rejected_raise[:reason_codes], 'K_UNSUPPORTED'

    unknown_field = source.sub('.right', '.depth')
    rejected_field = K.new.check_frontend(unknown_field, target: 'Rule.project')
    assert_equal 'UNKNOWN', rejected_field[:status]
    assert_includes rejected_field[:reason_codes], 'K_UNSUPPORTED'
  end
end
