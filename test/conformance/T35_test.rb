# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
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

    nested_early_return = <<~RUBY
      class Rule
        def self.choose(flag, x)
          if flag
            if x > 0
              return x
            end
            return nil
          end
          x + 1
        end
      end
    RUBY
    nested = K.new.check(nested_early_return, target: 'Rule.choose', parameter_types: { 'flag' => 'Bool', 'x' => 'Integer' })
    assert_equal 'CONDITIONAL', nested[:status], nested.inspect
    assert nested.dig(:obligations, 0, :evidence, :lean_valid)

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

    guarded = <<~RUBY
      class Rule
        def self.increment_if_present(x)
          if x != nil
            (x + 1) * 2
          else
            0
          end
        end
      end
    RUBY
    guarded_result = K.new.check(guarded, target: 'Rule.increment_if_present', parameter_types: { 'x' => 'NilableInteger' })
    assert_equal 'CONDITIONAL', guarded_result[:status], guarded_result.inspect
    assert guarded_result.dig(:obligations, 0, :evidence, :lean_valid)

    unsafe = K.new.check(guarded.sub('if x != nil', 'if x == nil'), target: 'Rule.increment_if_present', parameter_types: { 'x' => 'NilableInteger' })
    assert_equal 'UNKNOWN', unsafe[:status], unsafe.inspect
    assert_includes unsafe[:reason_codes], 'K_UNSUPPORTED'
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

    boolean_source = "class Rule\n def self.same(x, y)\n x && y\n end\nend"
    reordered = K.new.check(boolean_source, target: 'Rule.same', parameter_types: { 'x' => 'Bool', 'y' => 'Bool' }, ir_override: 'y && x')
    assert_equal 'CONDITIONAL', reordered[:status], reordered.inspect
    assert_equal true, reordered.dig(:obligations, 0, :evidence, :lean_valid)
    assert_includes reordered.dig(:obligations, 0, :evidence, :lean_source), 'rubyvow_k_boolean_equivalence'

    call = "class Rule\n def self.call(x)\n helper(x)\n end\nend"
    unsupported = K.new.check(call, target: 'Rule.call')
    assert_equal 'UNKNOWN', unsupported[:status]
    assert_includes unsupported[:reason_codes], 'K_UNSUPPORTED'

    ill_typed = K.new.check('class Rule\n def self.bad(x)\n x + true\n end\nend', target: 'Rule.bad')
    assert_equal 'UNKNOWN', ill_typed[:status]
    assert_includes ill_typed[:reason_codes], 'K_UNSUPPORTED'

    explicit_logical_call = K.new.check('class Rule\n def self.bad(x, y)\n x.&&(y)\n end\nend', target: 'Rule.bad', parameter_types: { 'x' => 'Bool', 'y' => 'Bool' })
    assert_equal 'UNKNOWN', explicit_logical_call[:status]
    assert_includes explicit_logical_call[:reason_codes], 'K_UNSUPPORTED'

    # Runtime snapshots are an external boundary. A method named capture! is
    # not treated as a pure record constructor or silently erased by K.
    capture = <<~RUBY
      class Rule
        def self.capture(snapshot, record)
          snapshot.capture!(record)
        end
      end
    RUBY
    capture_result = K.new.check(capture, target: 'Rule.capture')
    assert_equal 'UNKNOWN', capture_result[:status], capture_result.inspect
    assert_includes capture_result[:reason_codes], 'K_UNSUPPORTED'

    monkey_patch = <<~RUBY
      class Integer
        def +(other)
          0
        end
      end
      class Rule
        def self.bad(x)
          x + 1
        end
      end
    RUBY
    rejected_patch = K.new.check(monkey_patch, target: 'Rule.bad')
    assert_equal 'UNKNOWN', rejected_patch[:status]
    assert_includes rejected_patch[:reason_codes], 'K_UNSUPPORTED'

    shadowed_raise = <<~RUBY
      class Rule
        def self.raise(error)
          0
        end
        def self.fail_now
          raise TypeError
        end
      end
    RUBY
    rejected_shadow = K.new.check(shadowed_raise, target: 'Rule.fail_now', declared_exceptions: ['TypeError'])
    assert_equal 'UNKNOWN', rejected_shadow[:status]
    assert_includes rejected_shadow[:reason_codes], 'K_UNSUPPORTED'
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
    binding_row = result.dig(:obligations, 0, :evidence, :translation_node_certificate).find { |row| row['payload'] == 'amount' }
    assert_equal 'sequence', binding_row['ast_tag']
    assert_equal 'amount', binding_row['payload']
    assert_equal 'bind', binding_row['k_tag']
    assert_equal 'bind', binding_row['ir_tag']

    mutant = K.new.check(source, target: 'Rule.bound', ir_override: '(x + 2) * 2')
    assert_equal 'REFUTED', mutant[:status], mutant.inspect
    assert_equal(-3, mutant.dig(:obligations, 0, :counterexample, 'x'))
    assert_equal(-4, mutant.dig(:obligations, 0, :counterexample, 'source_result'))
    assert_equal(-2, mutant.dig(:obligations, 0, :counterexample, 'ir_result'))

    changed_source = source.sub('amount = x + 1', 'amount = x + 3')
    stale_artifact = K.new.check(changed_source, target: 'Rule.bound', ir_override: '(x + 1) * 2')
    assert_equal 'REFUTED', stale_artifact[:status], stale_artifact.inspect
    refute_nil stale_artifact.dig(:obligations, 0, :counterexample)
  end

  def test_frontend_erasure_uses_parsed_method_bodies_not_keyword_line_prefixes
    method = { class_name: 'Rule', singleton: true, name: 'apply', params: [{ name: 'x' }], body: "'record remains a Ruby string'" }
    lowered = K.new.send(:erase_frontend_syntax, [method], 'Rule')
    assert_includes lowered, "'record remains a Ruby string'"
    parsed = Prism.parse(lowered)
    assert parsed.success?, parsed.errors.map(&:message).join('; ')

    source = <<~RBV
      # rubyvow: 1
      class Rule
        verified def self.apply(x: Integer) -> Integer
          ensures result == x + 1
          record = x + 1
        end
      end
    RBV
    frontend = RubyVow::Frontend::Source.new('input.rbv', source).parse
    assert_empty frontend.errors
    translated = K.new.check_frontend(source, target: 'Rule.apply')
    assert_equal 'CONDITIONAL', translated[:status], translated.inspect
    assert_includes translated.dig(:obligations, 0, :evidence, :translation_source_ruby), 'record = x + 1'
    unindented_body = source.sub('          record = x + 1', 'record = x + 1')
    assert_empty RubyVow::Frontend::Source.new('input.rbv', unindented_body).parse.errors

    malformed_top_level = RubyVow::Frontend::Source.new('input.rbv', "# rubyvow: 2.0\n  record malformed\n").parse
    assert_equal 'INVALID_RECORD', malformed_top_level.errors.first[:code]

    competing_class = source + "\nclass Other\nend\n"
    rejected = K.new.check_frontend(competing_class, target: 'Rule.apply')
    assert_equal 'UNKNOWN', rejected[:status]
    assert_equal 'K_SOURCE_CLASS_SCOPE', rejected.dig(:errors, 0, :code)

    unknown_record = "# rubyvow: 2.0\nrecord Phantom(value: MissingType)\n" + source.lines.drop(1).join
    rejected_record = K.new.check_frontend(unknown_record, target: 'Rule.apply')
    assert_equal 'UNKNOWN', rejected_record[:status]
    assert_equal 'FRONTEND_UNKNOWN_TYPE', rejected_record.dig(:errors, 0, :code)
  end

  def test_frontend_k_replays_build_erasure_and_rejects_competing_or_dynamic_definitions
    source = <<~RBV
      # rubyvow: 1
      class Rule
        verified def self.withdraw(balance: Integer, amount: Integer) -> Integer
          ensures result == balance - amount
          balance - amount
        end
      end
    RBV
    valid = K.new.check_frontend(source, target: 'Rule.withdraw')
    assert_equal 'CONDITIONAL', valid[:status], valid.inspect
    assert valid.dig(:obligations, 0, :evidence, :lean_valid)

    competing_method = source.sub(/\nend\n\z/, "\n  def self.withdraw(balance, amount); 0; end\nend\n")
    duplicate = K.new.check_frontend(competing_method, target: 'Rule.withdraw')
    assert_equal 'UNKNOWN', duplicate[:status], duplicate.inspect
    assert_includes duplicate[:reason_codes], 'K_UNSUPPORTED'

    dynamic_method = source.sub(/\nend\n\z/, "\n  self.define_singleton_method(:withdraw) { |balance, amount| 0 }\nend\n")
    dynamic = K.new.check_frontend(dynamic_method, target: 'Rule.withdraw')
    assert_equal 'UNKNOWN', dynamic[:status], dynamic.inspect
    assert_includes dynamic[:reason_codes], 'K_UNSUPPORTED'
  end

  def test_build_erasure_lowers_calls_to_typed_static_keyword_abi
    source = <<~RBV
      # rubyvow: 1
      class Rule
        verified def self.bump(value: Integer) -> Integer
          ensures result == value + 1
          value + 1
        end
        def self.apply(x)
          bump(x)
        end
      end
    RBV
    erased, = RubyVow::Build.erase('input.rbv', source, 'input.rb')
    assert_includes erased, 'bump(value: x)'
    runtime = Module.new
    runtime.module_eval(erased, 'rubyvow-t35-keyword-call.rb', 1)
    assert_equal 4, runtime.const_get(:Rule).apply(3)

    nested = <<~RBV
      # rubyvow: 1
      class NestedRule
        verified def self.bump(value: Integer) -> Integer
          ensures result == value + 1
          value + 1
        end
        def self.apply(x)
          bump(bump(x))
        end
        def bump(value)
          value
        end
      end
    RBV
    nested_erased, = RubyVow::Build.erase('nested.rbv', nested, 'nested.rb')
    assert_includes nested_erased, 'bump(value: bump(value: x))'
    assert_includes nested_erased, "def bump(value)"
  end

  def test_frontend_rejects_misordered_static_keyword_labels
    source = <<~RUBY
      class Rule
        def self.combine(first:, second:)
          first + second
        end
        def self.apply(x, y)
          combine(second: x, first: y)
        end
      end
    RUBY
    result = K.new.check(source, target: 'Rule.apply')
    assert_equal 'UNKNOWN', result[:status], result.inspect
    assert_includes result[:reason_codes], 'K_UNSUPPORTED'
  end

  def test_zero_parameter_frontend_target_records_no_parameter_kind
    source = <<~RBV
      # rubyvow: 1
      class Rule
        verified def self.constant() -> Integer
          ensures result == 7
          7
        end
      end
    RBV
    result = K.new.check_frontend(source, target: 'Rule.constant')
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal 'none', result.dig(:obligations, 0, :evidence, :emitted_target, :parameter_kind)
  end

  def test_static_helper_calls_must_match_keyword_or_positional_parameter_kind
    keyword_helper = <<~RUBY
      class Rule
        def self.combine(first:, second:)
          first + second
        end
        def self.apply(x, y)
          combine(first: x, second: y)
        end
      end
    RUBY
    valid = K.new.check(keyword_helper, target: 'Rule.apply')
    assert_equal 'CONDITIONAL', valid[:status], valid.inspect

    positional_to_keyword = keyword_helper.sub('combine(first: x, second: y)', 'combine(x, y)')
    rejected_positional = K.new.check(positional_to_keyword, target: 'Rule.apply')
    assert_equal 'UNKNOWN', rejected_positional[:status], rejected_positional.inspect
    assert_includes rejected_positional[:reason_codes], 'K_UNSUPPORTED'

    positional_helper = keyword_helper.sub('first:, second:', 'first, second').sub('combine(first: x, second: y)', 'combine(first: x, second: y)')
    rejected_keywords = K.new.check(positional_helper, target: 'Rule.apply')
    assert_equal 'UNKNOWN', rejected_keywords[:status], rejected_keywords.inspect
    assert_includes rejected_keywords[:reason_codes], 'K_UNSUPPORTED'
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
    assert_match(/KExpr\.bind "__rubyvow_inline_\d+_value"/, result.dig(:obligations, 0, :evidence, :lean_source))
    assert_match(/IRExpr\.bind "__rubyvow_inline_\d+_value"/, result.dig(:obligations, 0, :evidence, :lean_source))
    assert_includes result.dig(:obligations, 0, :evidence, :lean_source), 'evalRuby'
    assert_equal true, result.dig(:obligations, 0, :evidence, :emitted_ruby_reparsed)
    emitted = result.dig(:obligations, 0, :evidence, :emitted_ruby)
    runtime = Module.new
    runtime.module_eval(emitted, 'rubyvow-t35-helper-target.rb', 1)
    assert_equal 8, runtime.const_get(:Rule).apply(3)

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

  def test_static_call_arguments_use_caller_environment_and_alpha_renamed_formals
    source = <<~RUBY
      class Rule
        def self.combine(left, right)
          total = left * 10
          total + right
        end
        def self.apply(left, right)
          combine(1, left) + combine(right, left)
        end
      end
    RUBY
    result = K.new.check(source, target: 'Rule.apply')
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    evidence = result.dig(:obligations, 0, :evidence)
    assert evidence[:lean_valid], evidence[:lean_output]
    assert_equal true, evidence[:emitted_ruby_reparsed]
    assert_match(/__rubyvow_inline_\d+_left/, evidence[:emitted_ruby])
    assert_match(/__rubyvow_inline_\d+_right/, evidence[:emitted_ruby])

    qualified = K.new.check(source.sub('combine(1, left)', 'Rule.combine(1, left)'), target: 'Rule.apply')
    assert_equal 'CONDITIONAL', qualified[:status], qualified.inspect

    wrong_arity = K.new.check(source.sub('combine(1, left)', 'combine(1)'), target: 'Rule.apply')
    assert_equal 'UNKNOWN', wrong_arity[:status], wrong_arity.inspect
    assert_includes wrong_arity[:reason_codes], 'K_UNSUPPORTED'

    optional_target = K.new.check('class Rule\n def self.apply(x = 0)\n x\n end\nend', target: 'Rule.apply')
    assert_equal 'UNKNOWN', optional_target[:status]
    assert_includes optional_target[:reason_codes], 'K_UNSUPPORTED'

    unsupported_signature = source.sub('def self.combine(left, right)', 'def self.combine(left, right = 0)')
    rejected_signature = K.new.check(unsupported_signature, target: 'Rule.apply')
    assert_equal 'UNKNOWN', rejected_signature[:status], rejected_signature.inspect
    assert_includes rejected_signature[:reason_codes], 'K_UNSUPPORTED'

    branch_helper = <<~RUBY
      class Rule
        def self.choose(flag, value)
          if flag
            selected = value + 1
            selected
          else
            0
          end
        end
        def self.apply(x)
          choose(x > 0, x)
        end
      end
    RUBY
    branched = K.new.check(branch_helper, target: 'Rule.apply')
    assert_equal 'CONDITIONAL', branched[:status], branched.inspect
    assert branched.dig(:obligations, 0, :evidence, :lean_valid)

    zero_argument_helper = <<~RUBY
      class Rule
        def self.base()
          40
        end
        def self.answer()
          base() + 2
        end
      end
    RUBY
    zero_arg = K.new.check(zero_argument_helper, target: 'Rule.answer')
    assert_equal 'CONDITIONAL', zero_arg[:status], zero_arg.inspect
    assert zero_arg.dig(:obligations, 0, :evidence, :lean_valid)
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
    record_evidence = record_result.dig(:obligations, 0, :evidence)
    assert_equal 'Point = Data.define(:left, :middle, :right)', record_evidence[:record_runtime]
    assert_includes record_result.dig(:obligations, 0, :assumptions), 'declared records are generated as ordered immutable CRuby Data.define classes'
    assert_equal Digest::SHA256.hexdigest(record_evidence[:record_runtime]), record_evidence[:record_runtime_digest]
    runtime_host = Module.new
    runtime_host.module_eval(record_evidence.fetch(:emitted_ruby), 'rubyvow-t35-record.rb', 1)
    rule_runtime = runtime_host.const_get(:Rule)
    assert_equal 7, rule_runtime.project(5)
    point = runtime_host.const_get(:Point).new(5, 6, 7)
    assert_raises(NoMethodError) { point.right = 8 }

    record_parameter_source = <<~RUBY
      class Rule
        def self.project_parameter(point)
          read_right(point)
        end
        def self.read_right(value)
          value.right
        end
      end
    RUBY
    parameter_result = K.new.check(record_parameter_source, target: 'Rule.project_parameter',
                                   parameter_types: { 'point' => 'Point' }, record_declarations: declarations)
    assert_equal 'CONDITIONAL', parameter_result[:status], parameter_result.inspect
    assert parameter_result.dig(:obligations, 0, :evidence, :lean_valid)
    parameter_runtime = Module.new
    parameter_runtime.module_eval(parameter_result.dig(:obligations, 0, :evidence, :emitted_ruby), 'rubyvow-t35-record-parameter.rb', 1)
    record_value = parameter_runtime.const_get(:Point).new(1, 2, 9)
    assert_equal 9, parameter_runtime.const_get(:Rule).project_parameter(record_value)

    local_record = <<~RUBY
      class Rule
        def self.project_local(x)
          point = Point.new(x, x + 1, x + 2)
          alias_point = point
          alias_point.right
        end
      end
    RUBY
    local_result = K.new.check(local_record, target: 'Rule.project_local', record_declarations: declarations)
    assert_equal 'CONDITIONAL', local_result[:status], local_result.inspect
    assert local_result.dig(:obligations, 0, :evidence, :lean_valid)

    helper_record = <<~RUBY
      class Rule
        def self.make_point(x)
          Point.new(x, x + 1, x + 2)
        end
        def self.project_helper(x)
          make_point(x).right
        end
      end
    RUBY
    helper_result = K.new.check(helper_record, target: 'Rule.project_helper', record_declarations: declarations)
    assert_equal 'CONDITIONAL', helper_result[:status], helper_result.inspect
    assert helper_result.dig(:obligations, 0, :evidence, :lean_valid)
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

    mutating_record = <<~RUBY
      class Rule
        def self.mutate(x)
          point = Point.new(x, x + 1, x + 2)
          point.right = 0
        end
      end
    RUBY
    rejected_mutation = K.new.check(mutating_record, target: 'Rule.mutate', record_declarations: declarations)
    assert_equal 'UNKNOWN', rejected_mutation[:status]
    assert_includes rejected_mutation[:reason_codes], 'K_UNSUPPORTED'

    custom_record_runtime = <<~RUBY
      Point = Struct.new(:left, :middle, :right)
      class Rule
        def self.project(x)
          Point.new(x, x + 1, x + 2).right
        end
      end
    RUBY
    rejected_custom_runtime = K.new.check(custom_record_runtime, target: 'Rule.project', record_declarations: declarations)
    assert_equal 'UNKNOWN', rejected_custom_runtime[:status]
    assert_includes rejected_custom_runtime[:reason_codes], 'K_UNSUPPORTED'
    collision = K.new.check(record, target: 'Rule.project', record_declarations: { 'String' => %w[left middle right] })
    assert_equal 'UNKNOWN', collision[:status]
    assert_includes collision[:reason_codes], 'K_UNSUPPORTED'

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

    exception_message = K.new.check(exception.sub('raise TypeError', 'raise TypeError, "detail"'), target: 'Rule.fail_now', declared_exceptions: ['TypeError'])
    assert_equal 'UNKNOWN', exception_message[:status]
    assert_includes exception_message[:reason_codes], 'K_UNSUPPORTED'
  end

  def test_frontend_bound_record_and_exception_declarations_drive_k_lowering
    source = <<~RBV
      # rubyvow: 2.0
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

    wrong_record_field_type = source.sub('Point.new(x, x + 1, bump(x) + 1)', 'Point.new(x, true, bump(x) + 1)')
    rejected_record_type = K.new.check_frontend(wrong_record_field_type, target: 'Rule.project')
    assert_equal 'UNKNOWN', rejected_record_type[:status]
    assert_includes rejected_record_type[:reason_codes], 'K_UNSUPPORTED'
  end

  def test_short_circuit_exception_outcomes_match_and_rescue_is_explicitly_outside_k
    source = <<~RUBY
      class Rule
        def self.safe_and(flag)
          flag && raise(RejectionError)
        end
        def self.safe_or(flag)
          flag || raise(RejectionError)
        end
      end
    RUBY
    and_result = K.new.check(source, target: 'Rule.safe_and', parameter_types: { 'flag' => 'Bool' }, declared_exceptions: ['RejectionError'])
    assert_equal 'CONDITIONAL', and_result[:status], and_result.inspect
    assert and_result.dig(:obligations, 0, :evidence, :lean_valid)
    or_result = K.new.check(source, target: 'Rule.safe_or', parameter_types: { 'flag' => 'Bool' }, declared_exceptions: ['RejectionError'])
    assert_equal 'CONDITIONAL', or_result[:status], or_result.inspect
    assert or_result.dig(:obligations, 0, :evidence, :lean_valid)

    rescue_source = <<~RUBY
      class Rule
        def self.swallow
          begin
            raise RejectionError
          rescue RejectionError
            0
          end
        end
      end
    RUBY
    rescue_result = K.new.check(rescue_source, target: 'Rule.swallow', declared_exceptions: ['RejectionError'])
    assert_equal 'UNKNOWN', rescue_result[:status], rescue_result.inspect
    assert_includes rescue_result[:reason_codes], 'K_UNSUPPORTED'

    value_short_circuit = "class Rule\n def self.value\n nil || 5\n end\nend"
    value_result = K.new.check(value_short_circuit, target: 'Rule.value')
    assert_equal 'CONDITIONAL', value_result[:status], value_result.inspect
    assert value_result.dig(:obligations, 0, :evidence, :lean_valid)

    false_branch = <<~RUBY
      class Rule
        def self.literal
          if false
            raise RejectionError
          else
            true
          end
        end
      end
    RUBY
    literal_result = K.new.check(false_branch, target: 'Rule.literal', declared_exceptions: ['RejectionError'])
    assert_equal 'CONDITIONAL', literal_result[:status], literal_result.inspect
    assert literal_result.dig(:obligations, 0, :evidence, :lean_valid)
  end

  def test_core_report_carries_k_correspondence_for_the_verified_target
    source = <<~RBV
      # rubyvow: 1
      class Rule
        verified def self.apply(x: Integer) -> Integer
          ensures result == x + 1
          record = x + 1
        end
      end
    RBV
    Dir.mktmpdir('rubyvow-t35') do |directory|
      path = File.join(directory, 'policy.rbv')
      File.write(path, source)
      report = RubyVow::Core.check(path)
      assert_equal ['Rule.apply'], report[:target]
      assert_equal ['CONDITIONAL'], report[:translation_checks].map { |item| item[:status] }
      assert_equal true, report[:translation_coverage_complete]
      assert_equal ['Rule.apply'], report[:translation_coverage_targets]
      assert_equal false, report[:translation_proved]
      assert_equal false, report[:translation_complete]
      correspondence = report.dig(:translation_checks, 0, :obligations, 0)
      assert_equal 'CONDITIONAL', correspondence[:status]
      assert_equal true, correspondence.dig(:evidence, :emitted_ruby_reparsed)
      assert_equal({ class_name: 'Rule', method_name: 'apply', singleton: true, parameters: ['x'], parameter_kind: 'keywords' }, correspondence.dig(:evidence, :emitted_target))
      node_rows = correspondence.dig(:evidence, :translation_node_certificate)
      assert_equal 'add', node_rows.first['ast_tag']
      assert_equal '+', node_rows.first['payload']
      assert_equal 'SOURCE_DERIVED_UNREPLAYED', correspondence.dig(:evidence, :translation_node_certificate_status)
      assert_equal Digest::SHA256.hexdigest(JSON.generate(node_rows)), correspondence.dig(:evidence, :translation_node_certificate_digest)
      coverage = correspondence.dig(:evidence, :translation_coverage_certificate)
      assert_equal node_rows, coverage.fetch('rows')
      assert_equal node_rows.length, coverage.fetch('k_node_count')
      assert_equal coverage.fetch('emitted_rows').length, coverage.fetch('emitted_semantic_node_count')
      assert_match(/\A[0-9a-f]{64}\z/, coverage.fetch('source_rows_digest'))
      assert_match(/\A[0-9a-f]{64}\z/, coverage.fetch('emitted_rows_digest'))
      assert_equal coverage.fetch('source_prism_inventory').length, coverage.fetch('source_prism_node_count')
      assert_equal coverage.fetch('emitted_prism_inventory').length, coverage.fetch('emitted_prism_node_count')
      assert_match(/\A[0-9a-f]{64}\z/, coverage.fetch('source_prism_inventory_digest'))
      assert_match(/\A[0-9a-f]{64}\z/, coverage.fetch('emitted_prism_inventory_digest'))
      refute_equal coverage.fetch('source_prism_inventory'), coverage.fetch('emitted_prism_inventory'),
        'source and erased artifact must each keep their own exact syntax denominator'
      assert_match(/class Rule\s+def self\.apply\(x:\)/, correspondence.dig(:evidence, :emitted_ruby))
      assert_includes correspondence.dig(:evidence, :translation_source_ruby), 'record = x + 1'
      assert_match(/\A[0-9a-f]{64}\z/, correspondence.dig(:evidence, :source_body_digest))
      assert_match(/\A[0-9a-f]{64}\z/, correspondence.dig(:evidence, :source_k_ast_digest))
      assert_match(/\A[0-9a-f]{64}\z/, correspondence.dig(:evidence, :emitted_body_digest))
      certificate = report.fetch(:translation_certificates).fetch(0)
      assert_equal 'K_CERTIFICATE_READY', certificate[:status]
      assert_equal false, certificate[:promotion_eligible]
      assert_equal correspondence.dig(:evidence, :translation_source_ruby), certificate.dig(:source, :normalized_ruby)
      assert_equal correspondence.dig(:evidence, :translation_node_certificate), certificate.dig(:source, :node_certificate)
      assert_equal correspondence.dig(:evidence, :emitted_target), certificate.dig(:artifact, :target)
      assert_equal correspondence.dig(:evidence, :emitted_ruby), certificate.dig(:artifact, :bytes)
      assert_equal Digest::SHA256.hexdigest(certificate.dig(:proof, :source)), certificate.dig(:proof, :digest)
      assert_equal Digest::SHA256.hexdigest(JSON.generate(RubyVow::Core.canonical_json_material(certificate.reject { |key, _value| key == :certificate_digest }))), certificate[:certificate_digest]
      tampered_certificate = Marshal.load(Marshal.dump(report))
      tampered_certificate[:translation_certificates][0][:artifact][:bytes] += "# changed\n"
      rejected_certificate = RubyVow::Core.replay_translation_certificates(path, tampered_certificate)
      assert_equal 'K_CERTIFICATE_MISMATCH', rejected_certificate.dig(:errors, 0, :code), rejected_certificate.inspect
      duplicate_certificate = Marshal.load(Marshal.dump(report))
      duplicate_certificate[:translation_certificates] << duplicate_certificate[:translation_certificates].first.dup
      rejected_duplicate = RubyVow::Core.replay_translation_certificates(path, duplicate_certificate)
      assert_equal 'K_CERTIFICATE_DUPLICATE_TARGET', rejected_duplicate.dig(:errors, 0, :code)
      assert_equal ['all declared ensures hold'], report[:obligations].map { |item| item[:claim] }
      assert_equal ['UNKNOWN'], report[:obligations].map { |item| item[:status] }
      assert_nil RubyVow::DependencyClosure.replay_translation(path, report)
      tampered_translation = Marshal.load(Marshal.dump(report))
      tampered_translation[:translation_checks][0][:status] = 'PROVED'
      assert_equal 'TRANSLATION_REPLAY_MISMATCH', RubyVow::DependencyClosure.replay_translation(path, tampered_translation).dig(:errors, 0, :code)

      record_path = File.join(directory, 'record_policy.rbv')
      File.write(record_path, <<~RBV)
        # rubyvow: 2.0
        record Point(left: Integer, right: Integer)
        class Rule
          verified def self.project(x: Integer) -> Integer
            ensures result == x + 1
            Point.new(x, x + 1).right
          end
        end
      RBV
      record_report = RubyVow::Core.check(record_path)
      assert_includes record_report[:tcb], 'CRuby Data.define ordered immutable record semantics'
      assert_equal 'CONDITIONAL', record_report.dig(:translation_checks, 0, :status)
      assert_equal 'Point = Data.define(:left, :right)', record_report.dig(:translation_checks, 0, :obligations, 0, :evidence, :record_runtime)
      assert_includes record_report.dig(:translation_certificates, 0, :tcb), 'CRuby Data.define ordered immutable record semantics'
    end
  end
end
