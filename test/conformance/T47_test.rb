# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../lib/rubyvow/core'
require_relative '../../lib/rubyvow/cli'
require_relative '../../lib/rubyvow/verification/generic_service'

class T47StackSequenceModelTest < Minitest::Test
  def setup
    @checker = RubyVow::Verification::StackModel.new
  end

  def test_generic_stack_push_pop_correspond_to_the_seq_model
    result = @checker.check(stack_source)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal %w[Stack.push:model_correspondence Stack.pop:model_correspondence], result[:obligations].map { |item| item[:id] }
    assert result[:obligations].all? { |item| item.dig(:evidence, :lean_valid) }
    assert result[:obligations].all? { |item| item[:basis] == 'conditional' && item[:assumptions].any? }

    stack = RubyVow::Verification::StackModel::RuntimeStack.new
    assert_nil stack.push('first')
    assert_nil stack.push('second')
    assert_equal ['first', 'second'], stack.model.values
    assert_equal 'second', stack.pop
    assert_equal ['first'], stack.model.values
    assert_equal 'first', stack.pop
    assert_empty stack.model.values
    assert_raises(IndexError) { stack.pop }
  end

  def test_stack_model_requires_selected_20_dialect
    result = @checker.check(stack_source.sub('# rubyvow: 2.0', '# rubyvow: 1.2'))
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_MODEL_DIALECT'
  end

  def test_generic_parameter_instantiation_rechecks_equality_laws_and_rejects_unproved_service_types
    renamed = stack_source.gsub(/\bT\b/, 'Element')
    result = @checker.check(renamed, instantiations: %w[Integer String])
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal 'Element', result.dig(:generic_parameter, :name)
    instances = result[:obligations].select { |item| item[:id].include?(':generic_instantiation') }
    assert_equal %w[Integer String], instances.map { |item| item[:instantiation] }
    assert instances.all? { |item| item[:status] == 'CONDITIONAL' && item.dig(:evidence, :lean_valid) }
    assert_equal %w[preconditions guarantees effects termination equality_laws], instances.first.dig(:evidence, :obligation_classes)
    assert_includes instances.first.dig(:evidence, :equality_laws), 'reflexivity'
    assert_equal 'value: Integer', instances.first.dig(:evidence, :instantiated_methods, 'push', :parameters)
    assert_equal 'Integer', instances.first.dig(:evidence, :instantiated_methods, 'pop', :return_type)
    assert_includes instances.first.dig(:evidence, :termination).fetch(:status), 'CONDITIONAL'
    assert_equal 'value: Element', result.dig(:generic_parameter, :method_templates, 'push', :parameters)
    assert_equal 'Element', result.dig(:generic_parameter, :method_templates, 'pop', :return_type)
    assert_equal 'conditional', instances.first[:basis]
    assert_equal Digest::SHA256.hexdigest(instances.first.dig(:evidence, :lean_source).b), instances.first[:artifact_digest]

    unsupported = @checker.check(renamed, instantiations: ['CustomComparable'])
    assert_equal 'UNKNOWN', unsupported[:status]
    assert_includes unsupported[:obligations].last[:reason_codes], 'GENERIC_INSTANTIATION_UNPROVEN'

    constrained = @checker.check(stack_source.sub('Stack[T]', 'Stack[T: ComparableService]'))
    assert_equal 'ERROR', constrained[:status]
    assert_includes constrained.dig(:errors).map { |error| error[:code] }, 'STACK_GENERIC_CONSTRAINT_UNVERIFIED'

    duplicate = @checker.check(renamed, instantiations: %w[Integer Integer])
    assert_equal 'ERROR', duplicate[:status]
    assert_includes duplicate.dig(:errors).map { |error| error[:code] }, 'STACK_INSTANTIATION_DUPLICATE'

    shadowed_return = @checker.check(stack_source.gsub('Stack[T]', 'Stack[Unit]'))
    assert_equal 'ERROR', shadowed_return[:status]
    assert_includes shadowed_return.dig(:errors).map { |error| error[:code] }, 'STACK_GENERIC_PARAMETER_RESERVED'
  end

  def test_concrete_sequence_snapshots_are_deeply_immutable_but_mutable_t_aliases_are_out_of_scope
    stack = RubyVow::Verification::StackModel::RuntimeStack.new
    value = ['initial']
    stack.push(value)
    snapshot = stack.model

    value << 'mutated through caller alias'

    assert_equal [['initial']], snapshot.values
    assert snapshot.values.first.frozen?
    assert_equal [['initial', 'mutated through caller alias']], stack.model.values
    assert_includes @checker.check(stack_source).dig(:obligations, 0, :assumptions),
      'T values remain stable while stored; mutation through aliases is outside this model'
  end

  def test_array_leak_reverse_append_assumed_law_and_effect_increase_are_rejected
    leaked = stack_source.sub("    nil\n", "    @items\n")
    result = @checker.check(leaked)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_ARRAY_LEAK'

    reversed = stack_source.sub('old(model.items).append(value)', 'value.append(old(model.items))')
    result = @checker.check(reversed)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_PUSH_CONTRACT'

    assumed = stack_source.sub('model items -> Seq[T] = snapshot(@items)', "model items -> Seq[T] = snapshot(@items)\n  assume T: ComparableService")
    result = @checker.check(assumed)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_MODEL_ASSUMPTION'

    effectful = stack_source.sub("modifies @items\n    ensures model.items == old(model.items).append(value)",
                                  "modifies @items\n    writes wall_time\n    ensures model.items == old(model.items).append(value)")
    result = @checker.check(effectful)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_EFFECT_INCREASE'

    extra_post = stack_source.sub("ensures model.items == old(model.items).append(value)",
      "ensures model.items == old(model.items).append(value)\n    ensures model.items.size >= 0")
    result = @checker.check(extra_post)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_PUSH_CONTRACT_COVERAGE'

    false_push_post = stack_source.sub('ensures model.items == old(model.items).append(value)',
      "ensures false\n    ensures model.items == old(model.items).append(value)")
    result = @checker.check(false_push_post)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_PUSH_CONTRACT_COVERAGE'

    extra_pop_pre = stack_source.sub('requires model.items.size > 0',
      "requires model.items.size > 0\n    requires value == value")
    result = @checker.check(extra_pop_pre)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_POP_CONTRACT_COVERAGE'

    false_pop_post = stack_source.sub('ensures result == old(model.items).last',
      "ensures false\n    ensures result == old(model.items).last")
    result = @checker.check(false_pop_post)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_POP_CONTRACT_COVERAGE'
  end

  def test_array_and_linked_implementations_share_the_seq_model_and_implementation_mutation_is_rejected
    linked = @checker.check(linked_stack_source)
    assert_equal 'CONDITIONAL', linked[:status], linked.inspect
    assert_equal %w[LinkedStack.push:model_correspondence LinkedStack.pop:model_correspondence], linked[:obligations].map { |item| item[:id] }
    assert linked[:obligations].all? { |item| item.dig(:evidence, :lean_valid) }
    assert_includes linked.dig(:obligations, 0, :evidence, :lean_source), 'rubyvow_linkedModel'
    assert_includes linked.dig(:obligations, 0, :assumptions),
      'the external Node primitive stores value and next exactly as the checked constructor and field accesses specify'
    assert_includes linked.dig(:obligations, 0, :trusted_components), 'Node primitive semantics'

    linked_integer = @checker.check(linked_stack_source, instantiations: ['Integer'])
    linked_instance = linked_integer[:obligations].find { |item| item[:id] == 'LinkedStack[Integer]:generic_instantiation' }
    refute_nil linked_instance
    assert_equal 'CONDITIONAL', linked_instance[:status]
    assert_includes linked_instance[:assumptions].first, 'Ruby Array#=='

    stack = RubyVow::Verification::StackModel::LinkedRuntimeStack.new
    assert_nil stack.push('first')
    assert_nil stack.push('second')
    assert_equal ['first', 'second'], stack.model.values
    assert_equal 'second', stack.pop
    assert_equal ['first'], stack.model.values

    # Contract and model stay fixed; only the linked implementation loses its
    # previous head, so the source translator must reject the mismatch.
    mutated = linked_stack_source.sub('Node.new(value, @head)', 'Node.new(value, nil)')
    rejected = @checker.check(mutated)
    assert_equal 'ERROR', rejected[:status]
    assert_includes rejected.dig(:errors).map { |error| error[:code] }, 'STACK_REPRESENTATION_MISMATCH'
  end

  def test_unmatched_end_and_nested_class_are_not_accepted_by_the_source_grammar
    unmatched = stack_source.sub("  end\nend\n", "  end\nend\nend\n")
    result = @checker.check(unmatched)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_SOURCE_STRUCTURE'

    nested = stack_source.sub("  verified def push", "  verified class Stack[T]\n    verified def push")
    result = @checker.check(nested)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_SOURCE_STRUCTURE'
  end

  def test_generic_method_service_contract_is_instantiated_and_replayed_per_concrete_type
    parsed = RubyVow::Frontend::Source.new('generic.rbv', generic_method_source).parse
    assert_empty parsed.errors
    method = parsed.methods.fetch(0)
    assert_equal [{ name: 'T', constraint: 'ComparableService' }], method[:type_parameters]
    assert_equal ['ComparableService'], method[:service_constraints]

    result = RubyVow::Verification::GenericService.new.check(method: method,
      instantiation: { type: 'Integer' }, service: comparable_service,
      source_binding: comparable_source_binding)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal %w[preconditions guarantees effects termination laws], result.dig(:evidence, :obligation_classes)
    assert result.dig(:evidence, :lean_valid)
    assert_equal 'Integer', result.dig(:evidence, :instantiated_contract, :return_type)

    equivalent = Marshal.load(Marshal.dump(comparable_service))
    equivalent_binding = equivalent[:implementations]['Integer']['compare'][:source_binding]
    equivalent_binding[:source_body] = 'a + (-b)'
    equivalent_binding[:parameter_names] = %w[a b]
    equivalent[:implementations]['Integer']['compare'][:parameters] = [
      { name: 'a', type: 'Integer' }, { name: 'b', type: 'Integer' }
    ]
    equivalent[:operations]['compare'][:parameters] = [{ name: 'a', type: 'T' }, { name: 'b', type: 'T' }]
    equivalent_method = Marshal.load(Marshal.dump(method))
    equivalent_method[:params] = [{ name: 'a', type: 'T' }, { name: 'b', type: 'T' }]
    result = RubyVow::Verification::GenericService.new.check(method: equivalent_method,
      instantiation: { type: 'Integer' }, service: equivalent, source_binding: equivalent_binding)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
  end

  def test_generic_service_rejects_wrong_operation_or_effect_and_does_not_infer_missing_laws
    method = RubyVow::Frontend::Source.new('generic.rbv', generic_method_source).parse.methods.fetch(0)
    wrong_operation = Marshal.load(Marshal.dump(comparable_service))
    wrong_operation[:implementations]['Integer']['compare'][:ensures] = ['result > 0']
    rejected = RubyVow::Verification::GenericService.new.check(method: method,
      instantiation: { type: 'Integer' }, service: wrong_operation,
      source_binding: comparable_source_binding)
    assert_equal 'ERROR', rejected[:status]
    assert_includes rejected.dig(:errors).map { |error| error[:code] }, 'GENERIC_SERVICE_CONTRACT_MISMATCH'

    effectful = Marshal.load(Marshal.dump(comparable_service))
    effectful[:implementations]['Integer']['compare'][:effects] = { writes: ['wall_time'] }
    rejected = RubyVow::Verification::GenericService.new.check(method: method,
      instantiation: { type: 'Integer' }, service: effectful,
      source_binding: comparable_source_binding)
    assert_equal 'ERROR', rejected[:status]
    assert_includes rejected.dig(:errors).map { |error| error[:code] }, 'GENERIC_SERVICE_EFFECT_MISMATCH'

    unproved = Marshal.load(Marshal.dump(comparable_service))
    unproved[:implementations]['Integer']['compare'].delete(:law_evidence)
    unknown = RubyVow::Verification::GenericService.new.check(method: method,
      instantiation: { type: 'Integer' }, service: unproved,
      source_binding: comparable_source_binding)
    assert_equal 'UNKNOWN', unknown[:status]
    assert_includes unknown.dig(:errors).map { |error| error[:code] }, 'GENERIC_SERVICE_LAWS_MISSING'

    unrelated_model = Marshal.load(Marshal.dump(comparable_service))
    unrelated_model[:implementations]['Integer']['compare'][:law_evidence][:lean_source] =
      "import Std\ndef rubyvow_compare_Integer (x y : Int) : Int := 0\ntheorem rubyvow_law_reflexivity (x : Int) : rubyvow_compare_Integer x x = 0 := by rfl\ntheorem rubyvow_law_transitivity (x y z : Int) (hxy : rubyvow_compare_Integer x y ≤ 0) (hyz : rubyvow_compare_Integer y z ≤ 0) : rubyvow_compare_Integer x z ≤ 0 := by simp [rubyvow_compare_Integer]\n"
    unknown = RubyVow::Verification::GenericService.new.check(method: method,
      instantiation: { type: 'Integer' }, service: unrelated_model,
      source_binding: comparable_source_binding)
    assert_equal 'UNKNOWN', unknown[:status]
    assert_includes unknown.dig(:errors).map { |error| error[:code] }, 'GENERIC_SERVICE_LAW_REPLAY_FAILED'

    malformed = Marshal.load(Marshal.dump(comparable_service))
    malformed[:implementations]['Integer']['compare'].delete(:requires)
    invalid = RubyVow::Verification::GenericService.new.check(method: method,
      instantiation: { type: 'Integer' }, service: malformed, source_binding: comparable_source_binding)
    assert_equal 'ERROR', invalid[:status]
    assert_includes invalid.dig(:errors).map { |error| error[:code] }, 'GENERIC_SERVICE_OPERATION_MALFORMED'
  end

  def test_cli_verifies_concrete_generic_instantiation_and_rejects_implementation_tampering
    require 'tempfile'
    require 'json'
    source = generic_cli_source
    with_generic_cli_source(source) do |path, manifest_path|
      binding = generic_cli_service_binding(source)
      File.write(manifest_path, JSON.generate('schema' => 1, 'bindings' => [
        { 'method_target' => '.pick', 'type_parameter' => 'T', 'type' => 'Integer', 'service' => binding }
      ]))
      code, report = run_cli_verify(path)
      assert_equal 3, code, report.inspect
      generic = report['obligations'].select { |item| item['scope'] == 'generic service instantiation' }
      classes = generic.map { |item| item['id'].split(':').last }.sort
      assert_equal %w[effects guarantees laws preconditions termination], classes, report['errors'].inspect
      assert generic.all? { |item| item['status'] == 'CONDITIONAL' }, generic.inspect
      assert report['input_manifest'].any? { |item| item['path'] == manifest_path }

      producer_report = JSON.parse(JSON.generate(RubyVow::Core.check(path)))
      service_row = producer_report.fetch('obligations').find { |item| item['scope'] == 'generic service instantiation' }
      service_row.dig('evidence')['lean_source'] += "\n-- tampered\n"
      rejected_artifact = RubyVow::Consumers.verify_source_report(path, producer_report)
      refute rejected_artifact.fetch('valid'), rejected_artifact.inspect
      assert rejected_artifact.fetch('errors').any? { |error| error.start_with?('GENERIC_') }, rejected_artifact.inspect

      baseline = JSON.parse(JSON.generate(RubyVow::Core.check(path)))
      ordinary_tamper = JSON.parse(JSON.generate(baseline))
      ordinary_tamper.fetch('obligations').find { |item| item['id'] == '.compare:ensures:1' }['source_digest'] = '0' * 64
      ordinary_reference_tamper = JSON.parse(JSON.generate(baseline))
      ordinary_reference_tamper.fetch('proof_ref').find { |item| item['obligation_id'] == '.compare:ensures:1' }['artifact_digest'] = '0' * 64
      ordinary_checked_tamper = JSON.parse(JSON.generate(baseline))
      ordinary_checked_tamper['checked_keys'].delete('.compare:ensures:1')
      [ordinary_tamper, ordinary_reference_tamper, ordinary_checked_tamper].each do |tampered_report|
        replay = RubyVow::EvidenceChecker.verify_isolated(path, tampered_report)
        refute replay[:valid], replay.inspect
        assert_equal 'REJECTED', replay[:decision]
      end

      unrelated = generic_cli_service_binding(source)
      unrelated.dig('implementations', 'Integer', 'compare', 'law_evidence')['lean_source'] =
        "import Std\ndef rubyvow_compare_Integer (x y : Int) : Int := 0\ntheorem rubyvow_law_reflexivity (x : Int) : rubyvow_compare_Integer x x = 0 := by rfl\ntheorem rubyvow_law_transitivity (x y z : Int) (hxy : rubyvow_compare_Integer x y ≤ 0) (hyz : rubyvow_compare_Integer y z ≤ 0) : rubyvow_compare_Integer x z ≤ 0 := by simp [rubyvow_compare_Integer]\n"
      File.write(manifest_path, JSON.generate('schema' => 1, 'bindings' => [
        { 'method_target' => '.pick', 'type_parameter' => 'T', 'type' => 'Integer', 'service' => unrelated }
      ]))
      code, unrelated_report = run_cli_verify(path)
      assert_equal 3, code, unrelated_report.inspect
      assert_includes unrelated_report.dig('errors').map { |item| item['code'] }, 'GENERIC_SERVICE_LAW_REPLAY_FAILED'

      File.write(manifest_path, JSON.generate('schema' => 1, 'bindings' => [
        { 'method_target' => '.pick', 'type_parameter' => 'T', 'type' => 'Integer', 'service' => binding }
      ]))
      File.binwrite(path, source.sub("  left - right\nend", "  left + right\nend"))
      raw = RubyVow::Core.check(path)
      assert_includes raw.dig(:errors).map { |item| item[:code] }, 'GENERIC_SERVICE_IMPLEMENTATION_BINDING_MISMATCH'
      code, tampered = run_cli_verify(path)
      assert_equal 3, code, tampered.inspect
      assert_equal true, tampered['independent_checker']
      assert_equal 'UNKNOWN', tampered['replay_result']
      stale_rows = tampered.fetch('obligations').select { |item| item['scope'] == 'generic service instantiation' }
      assert_equal 1, stale_rows.length, stale_rows.inspect
      assert_equal '.pick[Integer]:generic_service', stale_rows.first.fetch('id')
      assert_equal 'UNKNOWN', stale_rows.first.fetch('status')
      assert_includes stale_rows.first.fetch('reason_codes'), 'GENERIC_SERVICE_IMPLEMENTATION_BINDING_MISMATCH'
      refute_includes tampered.fetch('checked_keys'), stale_rows.first.fetch('id')
      assert_includes tampered.fetch('errors').map { |item| item['code'] }, 'GENERIC_SERVICE_IMPLEMENTATION_BINDING_MISMATCH'
    end
  end

  def test_malformed_generic_binding_rows_are_input_errors_with_target_coverage
    require 'json'
    source = generic_cli_source
    with_generic_cli_source(source) do |path, manifest_path|
      malformed_rows = [nil, {},
        { 'method_target' => '.pick', 'type_parameter' => 'T', 'type' => 'Integer',
          'service' => { 'name' => 'ComparableService', 'operations' => {}, 'implementations' => {} } }]
      malformed_service = generic_cli_service_binding(source)
      malformed_service['operations']['compare'] = nil
      malformed_rows << { 'method_target' => '.pick', 'type_parameter' => 'T', 'type' => 'Integer', 'service' => malformed_service }
      malformed_rows.each do |row|
        File.write(manifest_path, JSON.generate('schema' => 1, 'bindings' => [row]))
        raw = RubyVow::Core.check(path)
        assert_equal 'ERROR', raw[:status], raw.inspect
        assert_includes raw.dig(:errors).map { |item| item[:code] }, 'GENERIC_SERVICE_BINDING_INVALID'
        assert raw[:target].include?('.pick'), raw[:target].inspect
        assert raw[:expected_keys].any? { |key| key.start_with?('.pick[') }, raw[:expected_keys].inspect

        code, report = run_cli_verify(path)
        assert_equal 2, code, report.inspect
        assert_includes report.dig('errors').map { |item| item['code'] }, 'GENERIC_SERVICE_BINDING_INVALID'
        assert report['target'].include?('.pick'), report['target'].inspect
      end
    end
  end

  def test_generic_variables_without_manifest_rows_keep_unknown_target_obligations
    source = <<~RBV
      # rubyvow: 2.0
      verified def self.identity[T](value: T) -> T
        ensures result == value
        value
      end
    RBV
    with_generic_cli_source(source) do |path, manifest_path|
      File.write(manifest_path, JSON.generate('schema' => 1, 'bindings' => []))
      report = RubyVow::Core.check(path)
      assert_equal 'UNKNOWN', report[:status], report.inspect
      assert report[:target].include?('.identity'), report[:target].inspect
      assert report[:obligations].any? { |item| item[:id].start_with?('.identity[T]') }, report[:obligations].inspect
      assert_equal report[:obligations].map { |item| item[:id] }.sort, report[:expected_keys].sort

      code, cli_report = run_cli_verify(path)
      assert_equal 3, code, cli_report.inspect
      assert cli_report['target'].include?('.identity'), cli_report['target'].inspect
      assert cli_report['expected_keys'].any? { |key| key.start_with?('.identity[T]') }, cli_report['expected_keys'].inspect
    end
  end

  def test_generic_manifest_duplicate_json_keys_are_rejected
    require 'tempfile'
    with_generic_cli_source(generic_method_source) do |path, manifest_path|
      malformed_documents = [
        '{', '{}', 'null', '{"schema":1,"schema":1,"bindings":[]}'
      ]
      malformed_documents.each do |document|
        File.write(manifest_path, document)
        report = RubyVow::Core.check(path)
        assert_equal 'ERROR', report[:status], report.inspect
        assert_includes report.dig(:errors).map { |item| item[:code] }, 'GENERIC_SERVICE_MANIFEST_INVALID'
        assert report[:target].include?('.pick'), report[:target].inspect
        assert report[:expected_keys].any? { |key| key.start_with?('.pick[') }, report[:expected_keys].inspect
        code, cli_report = run_cli_verify(path)
        assert_equal 2, code, cli_report.inspect
        assert_includes cli_report.dig('errors').map { |item| item['code'] }, 'GENERIC_SERVICE_MANIFEST_INVALID'
      end
    end
  end

  def test_duplicate_generic_binding_rows_are_input_error_with_target_coverage
    require 'json'
    source = generic_cli_source
    with_generic_cli_source(source) do |path, manifest_path|
      row = { 'method_target' => '.pick', 'type_parameter' => 'T', 'type' => 'Integer', 'service' => generic_cli_service_binding(source) }
      File.write(manifest_path, JSON.generate('schema' => 1, 'bindings' => [row, row]))
      report = RubyVow::Core.check(path)
      assert_equal 'ERROR', report[:status], report.inspect
      assert_includes report.dig(:errors).map { |item| item[:code] }, 'GENERIC_SERVICE_BINDING_DUPLICATE'
      assert report[:target].include?('.pick'), report[:target].inspect
      assert report[:expected_keys].any? { |key| key.start_with?('.pick[') }, report[:expected_keys].inspect
      code, cli_report = run_cli_verify(path)
      assert_equal 2, code, cli_report.inspect
      assert_includes cli_report.dig('errors').map { |item| item['code'] }, 'GENERIC_SERVICE_BINDING_DUPLICATE'
    end
  end

  def test_unconstrained_parametric_projection_is_kernel_checked_and_replayed_from_source
    require 'json'
    identity = <<~RBV
      # rubyvow: 1
      verified def self.identity[T](value: T) -> T
        pure
        ensures result == value
        value
      end
    RBV
    renamed = <<~RBV
      # rubyvow: 1
      verified def self.choose_right[Element](left: Element, right: Element) -> Element
        pure
        requires true
        ensures right == result
        right
      end
    RBV
    with_generic_cli_source(identity) do |path, _manifest_path|
      raw = RubyVow::Core.check(path)
      obligation = raw.fetch(:obligations).fetch(0)
      assert_equal '.identity:ensures:1[parametric]', obligation.fetch(:id)
      assert_equal 'PROVED', obligation.fetch(:status)
      assert_equal 'lean', obligation.fetch(:backend)
      assert_equal 'kernel_checked', obligation.fetch(:assurance)
      assert_empty obligation.fetch(:axioms)

      replay = RubyVow::EvidenceChecker.verify_isolated(path, raw)
      assert replay.fetch(:valid), replay.inspect
      assert_equal 'UNKNOWN', replay.fetch(:decision)
      assert_includes replay.fetch(:checked_keys), obligation.fetch(:id)

      consumed = RubyVow::Consumers.verify_source_report(path, raw)
      assert consumed.fetch('valid'), consumed.inspect
      assert_equal 'UNKNOWN', consumed.fetch('decision')
      assert_equal true, consumed.dig('report', 'independent_checker')
      assert_equal false, consumed.dig('report', 'complete')
      code, cli_report = run_cli_verify(path)
      assert_equal 3, code, cli_report.inspect
      assert_equal 'CONDITIONAL', cli_report.fetch('status')
      assert_equal 'PROVED', cli_report.fetch('obligations').fetch(0).fetch('status')
      assert_equal true, cli_report.fetch('independent_checker')
      assert_equal 'UNKNOWN', cli_report.fetch('replay_result')

      tampered = JSON.parse(JSON.generate(raw))
      proof = tampered.fetch('obligations').fetch(0)
      source = proof.dig('evidence', 'lean_source')
      changed = source.sub('(hpre : True)', '(hpre : False)')
      refute_equal source, changed
      proof.dig('evidence')['lean_source'] = changed
      proof['artifact_digest'] = Digest::SHA256.hexdigest(changed.b)
      tampered.fetch('proof_ref').fetch(0)['artifact_digest'] = proof['artifact_digest']
      rejected = RubyVow::EvidenceChecker.verify_isolated(path, tampered)
      refute rejected.fetch(:valid), rejected.inspect
      assert_equal 'REJECTED', rejected.fetch(:decision)
      assert rejected.fetch(:errors).any? { |error| error.include?('GENERIC_PARAMETRIC_THEOREM_MISMATCH') }, rejected.inspect
    end

    with_generic_cli_source(renamed) do |path, _manifest_path|
      raw = RubyVow::Core.check(path)
      assert_equal 'PROVED', raw.fetch(:obligations).fetch(0).fetch(:status), raw.inspect
      replay = RubyVow::EvidenceChecker.verify_isolated(path, raw)
      assert replay.fetch(:valid), replay.inspect
      assert_equal 'UNKNOWN', replay.fetch(:decision)
    end
  end

  def test_unconstrained_parametric_projection_rejects_calls_operations_and_malformed_types
    examples = {
      'called body' => <<~RBV,
        verified def self.identity[T](value: T) -> T
          pure
          ensures result == value
          value()
        end
      RBV
      'called postcondition' => <<~RBV,
        verified def self.identity[T](value: T) -> T
          pure
          ensures result == value()
          value
        end
      RBV
      'block call body' => <<~RBV,
        verified def self.identity[T](value: T) -> T
          pure
          ensures result == value
          value { false }
        end
      RBV
      'extra postcondition expression' => <<~RBV,
        verified def self.identity[T](value: T) -> T
          pure
          ensures result == value; false
          value
        end
      RBV
      'operation body' => <<~RBV,
        verified def self.identity[T](value: T) -> T
          pure
          ensures result == value
          value + value
        end
      RBV
      'mismatched return type' => <<~RBV,
        verified def self.identity[T](value: T) -> Integer
          pure
          ensures result == value
          value
        end
      RBV
      'block body' => <<~RBV
        verified def self.identity[T](value: T) -> T
          pure
          ensures result == value
          [value].map { |item| item }.first
        end
      RBV
    }
    examples.each do |label, method|
      source = "# rubyvow: 1\n#{method}"
      with_generic_cli_source(source) do |path, _manifest_path|
        raw = RubyVow::Core.check(path)
        row = raw.fetch(:obligations).find { |item| item[:scope] == 'generic parametric' }
        assert row, "#{label}: #{raw.inspect}"
        assert_equal 'UNKNOWN', row.fetch(:status), "#{label}: #{row.inspect}"
        replay = RubyVow::EvidenceChecker.verify_isolated(path, raw)
        assert replay.fetch(:valid), "#{label}: #{replay.inspect}"
        assert_equal 'UNKNOWN', replay.fetch(:decision)
        refute replay.fetch(:checked_keys).include?(row.fetch(:id))
      end
    end
  end

  def test_surplus_models_and_mixed_representations_are_rejected_but_trailing_blanks_are_valid
    result = @checker.check(stack_source + "\n\n")
    assert_equal 'CONDITIONAL', result[:status], result.inspect

    extra_model = stack_source.sub("model items -> Seq[T] = snapshot(@items)",
      "model items -> Seq[T] = snapshot(@items)\n  model items -> Seq[T] = reverse(snapshot(@items))")
    result = @checker.check(extra_model)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_MODEL_DECLARATION'

    mixed_fields = linked_stack_source.sub("@head: Node[T]?", "@head: Node[T]?\n  @items: Array[T]")
    result = @checker.check(mixed_fields)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STACK_MODEL_REPRESENTATION'
  end

  private

  def stack_source
    <<~RBV
      # rubyvow: 2.0
      verified class Stack[T]
        @items: Array[T]
        model items -> Seq[T] = snapshot(@items)
        verified def push(value: T) -> Unit
          modifies @items
          ensures model.items == old(model.items).append(value)
          @items.push(value)
          nil
        end
        verified def pop() -> T
          requires model.items.size > 0
          modifies @items
          ensures result == old(model.items).last
          ensures model.items == old(model.items).drop_last
          @items.pop
        end
      end
    RBV
  end

  def linked_stack_source
    <<~RBV
      # rubyvow: 2.0
      verified class LinkedStack[T]
        @head: Node[T]?
        model items -> Seq[T] = reverse(traverse(@head))
        verified def push(value: T) -> Unit
          modifies @head
          ensures model.items == old(model.items).append(value)
          @head = Node.new(value, @head)
          nil
        end
        verified def pop() -> T
          requires model.items.size > 0
          modifies @head
          ensures result == old(model.items).last
          ensures model.items == old(model.items).drop_last
          value = @head.value
          @head = @head.next
          value
        end
      end
    RBV
  end

  def generic_method_source
    <<~RBV
      # rubyvow: 2.0
      verified def self.pick[T: ComparableService](left: T, right: T) -> T
        pure
        ensures result == left
        left
      end
    RBV
  end

  def comparable_service
    contract = { parameters: [{ name: 'left', type: 'T' }, { name: 'right', type: 'T' }],
      return_type: 'Integer', requires: [], ensures: ['result >= 0'], effects: { reads: [], writes: [] } }
    operation = { parameters: [{ name: 'left', type: 'Integer' }, { name: 'right', type: 'Integer' }],
      return_type: 'Integer', requires: [], ensures: ['result >= 0'], effects: { reads: [], writes: [] },
      termination: 'checked', source_binding: comparable_source_binding,
      law_evidence: { laws: ['reflexivity', 'transitivity'], lean_function: 'rubyvow_compare_Integer',
        lean_source: "import Std\ndef rubyvow_compare_Integer (x y : Int) : Int := x - y\ntheorem rubyvow_law_reflexivity (x : Int) : rubyvow_compare_Integer x x = 0 := by simp [rubyvow_compare_Integer]\ntheorem rubyvow_law_transitivity (x y z : Int) (hxy : rubyvow_compare_Integer x y ≤ 0) (hyz : rubyvow_compare_Integer y z ≤ 0) : rubyvow_compare_Integer x z ≤ 0 := by unfold rubyvow_compare_Integer at *; omega\n" } }
    { name: 'ComparableService', operation: 'compare', operations: { 'compare' => contract },
      implementations: { 'Integer' => { 'compare' => operation } } }
  end

  def comparable_source_binding
    { target: 'Integer#compare', source_digest: 'source-digest', body_digest: 'body-digest', contract_digest: 'contract-digest',
      source_body: 'left - right', parameter_names: %w[left right] }
  end

  def generic_cli_source
    <<~RBV
      # rubyvow: 2.0
      verified def self.pick[T: ComparableService](left: T, right: T) -> T
        pure
        ensures result == left
        left
      end
      verified def self.compare(left: Integer, right: Integer) -> Integer
        pure
        ensures result == left - right
        left - right
      end
    RBV
  end

  def generic_cli_service_binding(source)
    parsed = RubyVow::Frontend::Source.new('generic.rbv', source).parse
    implementation = parsed.methods.find { |method| method[:target] == '.compare' }
    source_digest = Digest::SHA256.hexdigest(source.b)
    operation = { 'parameters' => [{ 'name' => 'left', 'type' => 'Integer' }, { 'name' => 'right', 'type' => 'Integer' }],
      'return_type' => 'Integer', 'requires' => [], 'ensures' => ['result == left - right'],
      'effects' => { 'reads' => [], 'writes' => [], 'fails' => [] }, 'termination' => 'checked',
      'source_binding' => RubyVow::Core.generic_method_source_binding(implementation, source_digest),
      'law_evidence' => { 'laws' => ['reflexivity', 'transitivity'], 'lean_function' => 'rubyvow_compare_Integer',
        'lean_source' => "import Std\ndef rubyvow_compare_Integer (x y : Int) : Int := x - y\ntheorem rubyvow_law_reflexivity (x : Int) : rubyvow_compare_Integer x x = 0 := by simp [rubyvow_compare_Integer]\ntheorem rubyvow_law_transitivity (x y z : Int) (hxy : rubyvow_compare_Integer x y ≤ 0) (hyz : rubyvow_compare_Integer y z ≤ 0) : rubyvow_compare_Integer x z ≤ 0 := by unfold rubyvow_compare_Integer at *; omega\n" } }
    { 'name' => 'ComparableService', 'operation' => 'compare',
      'operations' => { 'compare' => { 'parameters' => [{ 'name' => 'left', 'type' => 'T' }, { 'name' => 'right', 'type' => 'T' }],
        'return_type' => 'Integer', 'requires' => [], 'ensures' => ['result == left - right'],
        'effects' => { 'reads' => [], 'writes' => [], 'fails' => [] } } },
      'implementations' => { 'Integer' => { 'compare' => operation } } }
  end

  def with_generic_cli_source(source)
    Tempfile.create(['rubyvow-generic-', '.rbv']) do |file|
      path = file.path
      manifest_path = path.sub(/\.rbv\z/, '.services.json')
      File.binwrite(path, source)
      yield path, manifest_path
    ensure
      File.delete(manifest_path) if manifest_path && File.file?(manifest_path)
    end
  end

  def run_cli_verify(path)
    oldout = $stdout
    sink = StringIO.new
    $stdout = sink
    code = RubyVow::CLI.run(['verify', path, '--format', 'json'])
    [code, JSON.parse(sink.string)]
  ensure
    $stdout = oldout
  end
end
