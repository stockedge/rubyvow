# frozen_string_literal: true

require 'minitest/autorun'
require 'fileutils'
require 'rbconfig'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'
require_relative '../../lib/rubyvow/cli'

class T48DependencyClosureTest < Minitest::Test
  def setup
    @checker = RubyVow::DependencyClosure
  end

  def release_manifest(report)
    generated = Array(report[:translation_checks]).flat_map do |check|
      Array(check[:obligations]).filter_map do |item|
        digest = item.dig(:evidence, :emitted_ruby_digest)
        next unless digest
        { target: check[:target], path: "generated/#{Digest::SHA256.hexdigest(check[:target])[0, 16]}.rb", digest: digest }
      end
    end
    { schema: 1, artifact_kind: 'release_source', synthetic_fixture: false,
      targets: report[:target], source_manifest: report[:input_manifest],
      expected_keys: report[:expected_keys], generated_artifacts: generated,
      allowed_axiom_types: RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES }
  end

  def test_transitive_local_dependency_closure_is_ordered_and_complete
    obligations = [
      { 'id' => 'base', 'dependency_ids' => [] },
      { 'id' => 'middle', 'dependency_ids' => ['base'] },
      { 'id' => 'app', 'dependency_ids' => ['middle'] }
    ]
    result = @checker.dependency_graph(obligations)
    assert_equal 'VALID', result[:status]
    assert_equal %w[base middle app], result[:closure]
  end

  def test_each_consumer_must_permit_the_full_transitive_axiom_closure
    obligations = [
      { 'id' => 'base', 'dependency_ids' => [], 'axioms' => ['P'],
        'evidence' => { 'approved_axiom_types' => { 'P' => 'P : Prop' } } },
      { 'id' => 'middle', 'dependency_ids' => ['base'], 'axioms' => [],
        'evidence' => { 'approved_axiom_types' => {} } },
      { 'id' => 'app', 'dependency_ids' => ['middle'], 'axioms' => [],
        'evidence' => { 'approved_axiom_types' => {} } }
    ]
    middle_only = { 'dependency_axiom_permissions' => {
      'middle' => { 'P' => 'P : Prop' }, 'app' => {}
    } }
    rejected = @checker.validate_transitive_axiom_permissions(obligations, middle_only)
    assert_equal 'REJECTED', rejected[:status]
    assert_equal 'DEPENDENCY_AXIOM_UNAPPROVED', rejected.dig(:errors, 0, :code)
    assert_match(/app.*P.*base/, rejected.dig(:errors, 0, :message))

    type_swap = { 'dependency_axiom_permissions' => {
      'middle' => { 'P' => 'P : Prop' }, 'app' => { 'P' => 'P : Type' }
    } }
    mismatch = @checker.validate_transitive_axiom_permissions(obligations, type_swap)
    assert_equal 'DEPENDENCY_AXIOM_TYPE_MISMATCH', mismatch.dig(:errors, 0, :code)

    explicitly_allowed = { 'dependency_axiom_permissions' => {
      'middle' => { 'P' => 'P : Prop' }, 'app' => { 'P' => 'P : Prop' }
    } }
    assert_nil @checker.validate_transitive_axiom_permissions(obligations, explicitly_allowed)
    missing = @checker.validate_transitive_axiom_permissions(obligations, {})
    assert_equal 'UNKNOWN', missing[:status]
    assert_equal 'DEPENDENCY_AXIOM_POLICY_MISSING', missing.dig(:errors, 0, :code)
  end

  def test_check_and_plain_build_do_not_need_solver_or_claim_proof
    Dir.mktmpdir('rubyvow-t48-static-check-') do |directory|
      source = File.join(directory, 'static.rbv')
      File.write(source, <<~RBV)
        # rubyvow: 1
        class StaticOnly
          verified def self.increment(value: Integer) -> Integer
            ensures result == value + 1
            value + 1
          end
        end
      RBV
      with_env('RUBYVOW_Z3' => File.join(directory, 'missing-z3.exe'),
               'RUBYVOW_LEAN' => File.join(directory, 'missing-lean.exe')) do
        output = StringIO.new
        prior_stdout = $stdout
        $stdout = output
        code = RubyVow::CLI.run(['check', source, '--format', 'json'])
        $stdout = prior_stdout
        report = JSON.parse(output.string)
        assert_equal 0, code, report.inspect
        assert_equal 'CHECKED', report.fetch('status')
        assert_equal 'NOT_RUN', report.fetch('proof_status')
        assert_empty report.fetch('obligations')

        destination = File.join(directory, 'plain-build')
        built = RubyVow::Build.build(inputs: [source], output: destination)
        assert_equal 'BUILT', built.fetch(:status)
        assert_equal false, built.fetch(:verified)
      ensure
        $stdout = prior_stdout if prior_stdout
      end
    end
  end

  def test_static_check_validates_supported_return_types_and_sidecar_sources
    Dir.mktmpdir('rubyvow-t48-static-types-') do |directory|
      mismatch = File.join(directory, 'mismatch.rbv')
      File.write(mismatch, <<~RBV)
        # rubyvow: 1
        class StaticMismatch
          verified def self.value(flag: Bool) -> Integer
            ensures result == 1
            flag
          end
        end
      RBV
      output = StringIO.new
      prior_stdout = $stdout
      $stdout = output
      code = RubyVow::CLI.run(['check', mismatch, '--format', 'json'])
      $stdout = prior_stdout
      report = JSON.parse(output.string)
      assert_equal 2, code, report.inspect
      assert_equal 'TYPE_MISMATCH', report.dig('errors', 0, 'code')

      implementation = File.join(directory, 'sidecar.rb')
      sidecar = File.join(directory, 'sidecar.rbvs')
      File.write(implementation, "class Sidecar\n  def self.value(x)\n    x + 1\n  end\nend\n")
      File.write(sidecar, <<~SPEC)
        spec Sidecar.value
        verified (x: Integer) -> Integer
          ensures result == x + 1
        end
      SPEC
      output = StringIO.new
      $stdout = output
      sidecar_code = RubyVow::CLI.run(['check', sidecar, '--format', 'json'])
      $stdout = prior_stdout
      sidecar_report = JSON.parse(output.string)
      assert_equal 0, sidecar_code, sidecar_report.inspect
      assert_equal 'CHECKED', sidecar_report.fetch('status')
      assert_equal ['Sidecar.value'], sidecar_report.fetch('target')
    ensure
      $stdout = prior_stdout if prior_stdout
    end
  end

  def test_static_check_rejects_invalid_operands_nil_and_unknown_locals
    cases = [
      ['flag + 1', 'TYPE_MISMATCH', 2],
      ['nil', 'TYPE_MISMATCH', 2],
      ['missing + 1', 'STATIC_BODY_UNSUPPORTED', 3]
    ]
    cases.each do |body, reason, expected_code|
      Dir.mktmpdir('rubyvow-t48-static-body-') do |directory|
        source = File.join(directory, 'body.rbv')
        File.write(source, <<~RBV)
          # rubyvow: 1
          class StaticBody
            verified def self.value(flag: Bool) -> Integer
              ensures result == 1
              #{body}
            end
          end
        RBV
        output = StringIO.new
        prior_stdout = $stdout
        $stdout = output
        code = RubyVow::CLI.run(['check', source, '--format', 'json'])
        $stdout = prior_stdout
        report = JSON.parse(output.string)
        assert_equal expected_code, code, report.inspect
        observed = report.dig('errors', 0, 'code') || report.dig('unresolved_checks', 0, 'code')
        assert_equal reason, observed, report.inspect
      ensure
        $stdout = prior_stdout if prior_stdout
      end
    end
  end

  def test_static_check_narrows_nullable_branches_without_accepting_casts_or_mutating_guards
    Dir.mktmpdir('rubyvow-t48-nullable-flow-') do |directory|
      run_check = lambda do |name, body, parameter_type: 'Integer?', return_type: 'Integer'|
        path = File.join(directory, "#{name}.rbv")
        parameter_name = parameter_type == 'Bool' ? 'flag' : 'value'
        post = return_type == 'Bool' ? 'ensures result == true || result == false' : 'ensures result >= 0'
        File.write(path, "# rubyvow: 1\nclass NullableFlow#{name}\n  verified def self.value(#{parameter_name}: #{parameter_type}) -> #{return_type}\n    #{post}\n#{body}\n  end\nend\n")
        output = StringIO.new
        prior_stdout = $stdout
        $stdout = output
        code = RubyVow::CLI.run(['check', path, '--format', 'json'])
        [code, JSON.parse(output.string)]
      ensure
        $stdout = prior_stdout if prior_stdout
      end

      code, valid = run_check.call('Guarded', <<~RUBY)
          if value.nil?
            0
          else
            value
          end
      RUBY
      assert_equal 0, code, valid.inspect
      assert_equal 'CHECKED', valid.fetch('status')
      assert_equal 'NOT_RUN', valid.fetch('proof_status')

      code, negated_guard = run_check.call('NegatedGuard', <<~RUBY)
          if !value.nil?
            -value
          else
            0
          end
      RUBY
      assert_equal 0, code, negated_guard.inspect
      assert_equal 'CHECKED', negated_guard.fetch('status')

      code, unary_and_short_circuit = run_check.call('OldOperators', '!flag && flag', parameter_type: 'Bool', return_type: 'Bool')
      assert_equal 0, code, unary_and_short_circuit.inspect
      assert_equal 'CHECKED', unary_and_short_circuit.fetch('status')

      code, cast = run_check.call('Cast', 'value')
      assert_equal 2, code, cast.inspect
      assert_equal 'TYPE_MISMATCH', cast.dig('errors', 0, 'code')

      code, unsafe = run_check.call('Unsafe', 'value + 1')
      assert_equal 2, code, unsafe.inspect
      assert_equal 'TYPE_MISMATCH', unsafe.dig('errors', 0, 'code')

      code, invalid_guard = run_check.call('InvalidGuard', <<~RUBY)
          if value.nil?
            value + 1
          else
            value
          end
      RUBY
      assert_equal 2, code, invalid_guard.inspect
      assert_equal 'TYPE_MISMATCH', invalid_guard.dig('errors', 0, 'code')

      code, safe_navigation = run_check.call('SafeNavigation', <<~RUBY)
          if value&.nil?
            0
          else
            value
          end
      RUBY
      assert_equal 3, code, safe_navigation.inspect
      assert_equal 'STATIC_BODY_UNSUPPORTED', safe_navigation.dig('unresolved_checks', 0, 'code')

      code, assignment = run_check.call('Assignment', <<~RUBY)
          if value.nil? && (value = nil; true)
            0
          else
            value
          end
      RUBY
      assert_equal 3, code, assignment.inspect
      assert_equal 'STATIC_BODY_UNSUPPORTED', assignment.dig('unresolved_checks', 0, 'code')
    end
  end

  def test_missing_duplicate_and_cyclic_dependencies_are_rejected
    missing = @checker.dependency_graph([{ 'id' => 'app', 'dependency_ids' => ['not-present'] }])
    assert_equal 'REJECTED', missing[:status]
    assert_equal 'DEPENDENCY_MISSING', missing.dig(:errors, 0, :code)

    cycle = @checker.dependency_graph([
      { 'id' => 'a', 'dependency_ids' => ['b'] }, { 'id' => 'b', 'dependency_ids' => ['a'] }
    ])
    assert_equal 'DEPENDENCY_CYCLE', cycle.dig(:errors, 0, :code)

    duplicate = @checker.dependency_graph([
      { 'id' => 'same', 'dependency_ids' => [] }, { 'id' => 'same', 'dependency_ids' => [] }
    ])
    assert_equal 'DEPENDENCY_ID_INVALID', duplicate.dig(:errors, 0, :code)
  end

  def test_report_source_binding_supports_single_and_multi_source_manifests
    one = [{ 'path' => 'one.rbv', 'digest' => 'a' * 64 }]
    assert_equal 'a' * 64, @checker.report_source_digest(one)
    multiple = [one.first, { 'path' => 'impl.rb', 'digest' => 'b' * 64 }]
    material = "one.rbv\0#{'a' * 64}\nimpl.rb\0#{'b' * 64}"
    assert_equal Digest::SHA256.hexdigest(material), @checker.report_source_digest(multiple)
    assert_nil @checker.report_source_digest([{ 'path' => '../outside.rb', 'digest' => 'bad' }])
  end

  def test_external_candidate_source_is_allowed_only_under_explicit_candidate_root
    root = File.expand_path('../..', __dir__)
    Dir.mktmpdir('rubyvow-candidate-root-') do |candidate_root|
      source = File.join(candidate_root, 'candidate.rbv')
      bytes = "class Rule\nend\n"
      File.write(source, bytes)
      manifest = [{ 'path' => source, 'digest' => Digest::SHA256.file(source).hexdigest }]
      assert_raises(ArgumentError) { @checker.normalize_sources(manifest, root) }
      normalized = @checker.normalize_sources(manifest, root, candidate_source_root: candidate_root)
      assert_equal File.realpath(source), normalized.first.fetch('path')
    end

    Dir.mktmpdir('rubyvow-other-root-') do |other_root|
      source = File.join(other_root, 'outside.rbv')
      bytes = "class Rule\nend\n"
      File.write(source, bytes)
      manifest = [{ 'path' => source, 'digest' => Digest::SHA256.file(source).hexdigest }]
      candidate_root = Dir.mktmpdir('rubyvow-allowed-root-')
      assert_raises(ArgumentError) do
        @checker.normalize_sources(manifest, root, candidate_source_root: candidate_root)
      end
    ensure
      FileUtils.remove_entry(candidate_root) if candidate_root && File.directory?(candidate_root)
    end
  end

  def test_translation_gate_binds_every_target_to_reparsed_generated_ruby_bytes
    bytes = "class Counter\n  def self.bump(x)\n    x + 1\n  end\nend\n"
    digest = Digest::SHA256.hexdigest(bytes)
    report = {
      'target' => ['Counter.bump'], 'translation_complete' => true,
      'translation_checks' => [{ 'target' => 'Counter.bump', 'status' => 'PROVED',
        'obligations' => [{ 'id' => 'Counter.bump:k_correspondence', 'evidence' => {
          'emitted_ruby' => bytes, 'emitted_ruby_digest' => digest,
          'reparsed_artifact_digest' => digest, 'emitted_ruby_reparsed' => true
        } }] }]
    }
    manifest = { 'generated_artifacts' => [{ 'target' => 'Counter.bump', 'path' => 'generated/counter.rb', 'digest' => digest }] }
    assert_nil @checker.validate_translation(report, manifest)
    assert_equal bytes, @checker.normalized_generated_artifacts(report).first['bytes']

    omitted = Marshal.load(Marshal.dump(report))
    omitted['translation_checks'] = []
    assert_equal 'TRANSLATION_CHECKS_MISSING', @checker.validate_translation(omitted, manifest).dig(:errors, 0, :code)

    swapped = Marshal.load(Marshal.dump(manifest))
    swapped['generated_artifacts'][0]['digest'] = 'f' * 64
    assert_equal 'GENERATED_ARTIFACT_MISMATCH', @checker.validate_translation(report, swapped).dig(:errors, 0, :code)

    tampered = Marshal.load(Marshal.dump(report))
    tampered['translation_checks'][0]['obligations'][0]['evidence']['emitted_ruby'] += "# changed\n"
    assert_equal 'TRANSLATION_ARTIFACT_MISSING', @checker.validate_translation(tampered, manifest).dig(:errors, 0, :code)

    unsafe_path = Marshal.load(Marshal.dump(manifest))
    unsafe_path['generated_artifacts'][0]['path'] = '../outside.rb'
    assert_equal 'GENERATED_ARTIFACTS_INVALID', @checker.validate_translation(report, unsafe_path).dig(:errors, 0, :code)

    wrong_target = Marshal.load(Marshal.dump(report))
    wrong_bytes = "class Counter\n  def self.other(x)\n    x + 1\n  end\nend\n"
    wrong_digest = Digest::SHA256.hexdigest(wrong_bytes)
    wrong_evidence = wrong_target['translation_checks'][0]['obligations'][0]['evidence']
    wrong_evidence['emitted_ruby'] = wrong_bytes
    wrong_evidence['emitted_ruby_digest'] = wrong_digest
    wrong_evidence['reparsed_artifact_digest'] = wrong_digest
    wrong_manifest = Marshal.load(Marshal.dump(manifest))
    wrong_manifest['generated_artifacts'][0]['digest'] = wrong_digest
    assert_equal 'TRANSLATION_ARTIFACT_MISSING', @checker.validate_translation(wrong_target, wrong_manifest).dig(:errors, 0, :code)
  end

  def test_translation_gate_rejects_target_alias_and_conditional_proof
    report = { 'target' => ['A.one'], 'translation_complete' => true,
      'translation_checks' => [{ 'target' => 'A.two', 'status' => 'PROVED', 'obligations' => [] }] }
    result = @checker.validate_translation(report, { 'generated_artifacts' => [] })
    assert_equal 'TRANSLATION_TARGET_MISMATCH', result.dig(:errors, 0, :code)
    report['translation_checks'][0]['target'] = 'A.one'
    report['translation_checks'][0]['status'] = 'CONDITIONAL'
    result = @checker.validate_translation(report, { 'generated_artifacts' => [] })
    assert_equal 'TRANSLATION_NOT_PROVED', result.dig(:errors, 0, :code)
  end

  def test_translation_bridge_replay_requires_exact_target_coverage_and_forwards_runtime_metadata
    missing = @checker.verify_translation_bridges([])
    assert_equal 1, missing.length
    assert_equal 'K_BRIDGE_COVERAGE_MISSING', missing.first.dig('errors', 0, 'code')

    no_obligation = @checker.verify_translation_bridges([{ 'target' => 'Rule.apply', 'obligations' => [] }])
    assert_equal 'K_BRIDGE_UNAVAILABLE', no_obligation.first.dig('errors', 0, 'code')

    missing_evidence = @checker.verify_translation_bridges([{ 'target' => 'Rule.apply', 'obligations' => [{ 'evidence' => nil }] }])
    assert_equal 'K_BRIDGE_UNAVAILABLE', missing_evidence.first.dig('errors', 0, 'code')

    duplicate = @checker.verify_translation_bridges([
      { 'target' => 'Rule.apply', 'obligations' => [] },
      { 'target' => 'Rule.apply', 'obligations' => [] }
    ])
    assert_equal 1, duplicate.length
    assert_equal 'K_BRIDGE_COVERAGE_INVALID', duplicate.first.dig('errors', 0, 'code')

    evidence = {
      'translation_source_ruby' => 'source bytes', 'emitted_ruby' => 'generated bytes',
      'emitted_target' => { 'class_name' => 'Rule', 'method_name' => 'apply', 'singleton' => true, 'parameters' => [] },
      'translation_node_certificate' => [{ 'path' => [], 'child_paths' => [], 'ast_tag' => 'nil', 'k_tag' => 'nil', 'ir_tag' => 'nil', 'output_tag' => 'nil', 'payload' => 'nil' }],
      'translation_node_certificate_digest' => 'd' * 64, 'translation_source_ruby_digest' => 's' * 64,
      'emitted_ruby_digest' => 'e' * 64, 'record_declarations' => { 'Point' => %w[left right] },
      'declared_exceptions' => ['RejectionError'], 'parameter_types' => { 'point' => 'Point' },
      'source_k_tree' => [:expr, [:nil]], 'reparsed_ir_tree' => [:expr, [:nil]]
    }
    evidence['translation_coverage_certificate'] = {
      'schema' => 1, 'rows' => evidence.fetch('translation_node_certificate'),
      'source_paths_digest' => 'p' * 64, 'metadata_digest' => 'm' * 64
    }
    evidence['translation_coverage_certificate_digest'] = Digest::SHA256.hexdigest(JSON.generate(evidence.fetch('translation_coverage_certificate')))
    missing_coverage = Marshal.load(Marshal.dump(evidence))
    missing_coverage.delete('translation_coverage_certificate')
    missing_coverage.delete('translation_coverage_certificate_digest')
    missing_result = @checker.verify_translation_bridges([
      { 'target' => 'Rule.apply', 'obligations' => [{ 'evidence' => missing_coverage }] }
    ])
    assert_equal 'K_BRIDGE_UNAVAILABLE', missing_result.first.dig('errors', 0, 'code')
    assert_match(/coverage certificate/, missing_result.first.dig('errors', 0, 'message'))

    check = { 'target' => 'Rule.apply', 'obligations' => [{ 'evidence' => evidence }] }
    seen = nil
    fake_bridge = lambda do |**arguments|
      seen = arguments
      { status: 'KERNEL_CHECKED', valid: true, errors: [] }
    end
    prism_bridge = RubyVow::Verification::PrismBridge
    original_bridge = prism_bridge.method(:check_artifacts)
    prism_bridge.define_singleton_method(:check_artifacts, &fake_bridge)
    begin
      bridge_result = @checker.verify_translation_bridges([check])
    ensure
      prism_bridge.define_singleton_method(:check_artifacts, original_bridge)
    end
    assert_equal 'KERNEL_CHECKED', bridge_result.first['status']
    assert_equal evidence['record_declarations'], seen[:record_declarations]
    assert_equal evidence['declared_exceptions'], seen[:declared_exceptions]
    assert_equal evidence['parameter_types'], seen[:parameter_types]
    assert_equal evidence['emitted_target'], seen[:emitted_target]
    assert_equal evidence['translation_node_certificate'], seen[:translation_node_certificate]
    assert_equal evidence['translation_coverage_certificate'], seen[:coverage_certificate]
    assert_equal evidence['source_k_tree'], seen[:source_k_tree]
    assert_equal evidence['reparsed_ir_tree'], seen[:reparsed_ir_tree]
  end

  def test_only_independently_proved_and_nonsynthetic_reports_can_reach_replay
    report = { schema: 3, status: 'SMT_VALID', complete: false, independent_checker: false,
               target: ['T48Fixture.method'], input_manifest: [], expected_keys: [], checked_keys: [],
               goal_digest: 'a' * 64, checker_digest: 'b' * 64, environment_digest: 'c' * 64,
               proof_ref: [], tcb: ['Lean'], obligations: [] }
    manifest = { schema: 1, artifact_kind: 'release_source', targets: ['T48Fixture.method'],
                 source_manifest: [], expected_keys: [], allowed_axiom_types: {} }
    result = @checker.check(report: report, manifest: manifest)
    assert_equal 'UNKNOWN', result[:status]
    assert_equal 'REPORT_NOT_PROVED', result.dig(:errors, 0, :code)

    manifest[:artifact_kind] = 'synthetic_fixture'
    rejected = @checker.check(report: report, manifest: manifest)
    assert_equal 'REJECTED', rejected[:status]
    assert_equal 'SYNTHETIC_INPUT_FORBIDDEN', rejected.dig(:errors, 0, :code)

    manifest[:artifact_kind] = 'release_source'
    report[:schema] = 2
    old_schema = @checker.check(report: report, manifest: manifest)
    assert_equal 'REPORT_SCHEMA_UNSUPPORTED', old_schema.dig(:errors, 0, :code)
  end

  def test_independent_source_replay_binds_scope_axioms_and_dependency_edges
    Dir.mktmpdir('rubyvow-obligation-metadata-') do |directory|
      source = File.join(directory, 'policy.rbv')
      File.write(source, <<~RBV)
        # rubyvow: 1
        class Rule
          verified def self.apply(x: Integer) -> Integer
            requires x >= 0
            ensures result == x + 1
            x + 1
          end
        end
      RBV
      expected = RubyVow::EvidenceChecker.expected_from_source(source)
      ids = expected.fetch(:obligations).map { |item| item.fetch('id') }
      base = {
        'schema' => 3,
        'target' => expected.fetch(:obligations).map { |item| item.fetch('target') }.uniq,
        'policy_digest' => expected.fetch(:digest),
        'goal_digest' => Digest::SHA256.hexdigest(JSON.generate({
          'targets' => ids.map { |id| id.sub(/:(?:ensures(?:_on)?|termination|verification|exception|call_precondition)(?::.*)?\z/, '') }.uniq.sort,
          'goals' => expected.fetch(:obligations).map do |item|
            { 'id' => item.fetch('id'), 'claim' => "requires -> #{item.fetch('claim')}" }
          end.sort_by { |item| item.fetch('id') }
        })),
        'proof_ref' => expected.fetch(:obligations).map do |item|
          { 'obligation_id' => item.fetch('id'), 'artifact_digest' => nil }
        end,
        'obligations' => expected.fetch(:obligations).map do |item|
          { 'id' => item.fetch('id'), 'claim' => "requires -> #{item.fetch('claim')}",
            'status' => 'UNKNOWN', 'source_digest' => expected.fetch(:digest),
            'scope' => 'ir', 'requested_scope' => 'ir', 'basis' => nil,
            'axioms' => [], 'dependency_ids' => [], 'evidence' => nil }
        end,
        'expected_keys' => ids, 'checked_keys' => []
      }
      assert RubyVow::EvidenceChecker.verify(source, base).fetch(:valid)

      changed_dependency = Marshal.load(Marshal.dump(base))
      changed_dependency['obligations'][0]['dependency_ids'] = ['invented-edge']
      replay = RubyVow::EvidenceChecker.verify(source, changed_dependency)
      refute replay.fetch(:valid)
      assert_includes replay.fetch(:errors), "OBLIGATION_DEPENDENCY_MISMATCH:#{ids.first}"

      changed_scope = Marshal.load(Marshal.dump(base))
      changed_scope['obligations'][0]['requested_scope'] = 'source'
      replay = RubyVow::EvidenceChecker.verify(source, changed_scope)
      refute replay.fetch(:valid)
      assert_includes replay.fetch(:errors), "OBLIGATION_SCOPE_MISMATCH:#{ids.first}"

      changed_axioms = Marshal.load(Marshal.dump(base))
      changed_axioms['obligations'][0]['axioms'] = ['unapproved.Axiom']
      replay = RubyVow::EvidenceChecker.verify(source, changed_axioms)
      refute replay.fetch(:valid)
      assert_includes replay.fetch(:errors), "OBLIGATION_AXIOMS_MISMATCH:#{ids.first}"

      missing_metadata = Marshal.load(Marshal.dump(base))
      missing_metadata['obligations'][0].delete('basis')
      replay = RubyVow::EvidenceChecker.verify(source, missing_metadata)
      refute replay.fetch(:valid)
      assert_includes replay.fetch(:errors), 'OBLIGATION_METADATA_MISSING'
    end
  end

  def test_manifest_rejects_generated_artifact_path_collisions_with_sources
    Dir.mktmpdir('rubyvow-artifact-collision-') do |directory|
      source = File.join(directory, 'policy.rbv')
      File.write(source, 'source bytes')
      digest = Digest::SHA256.file(source).hexdigest
      report = { 'target' => ['Rule.apply'], 'input_manifest' => [{ 'path' => source, 'digest' => digest }] }
      manifest = { 'targets' => ['Rule.apply'], 'expected_keys' => [], 'allowed_axiom_types' => {},
        'source_manifest' => [{ 'path' => 'policy.rbv', 'digest' => digest }],
        'generated_artifacts' => [{ 'target' => 'Rule.apply', 'path' => 'policy.rbv', 'digest' => 'a' * 64 }] }
      result = @checker.validate_manifest(report, manifest, directory)
      assert_equal 'GENERATED_ARTIFACTS_INVALID', result.dig(:errors, 0, :code)
    end
  end

  def test_real_source_proof_candidate_replays_without_public_promotion
    source = File.expand_path('../../examples/verified_withdraw.rbv', __dir__)
    report = RubyVow::Core.check(source, replay_candidate: true)
    complete_shape = @checker.candidate_report_shape(RubyVow::EvidenceChecker.stringify(report))
    assert_nil complete_shape, complete_shape.inspect
    missing_metadata = Marshal.load(Marshal.dump(RubyVow::EvidenceChecker.stringify(report)))
    missing_metadata['obligations'][0].delete('requested_scope')
    malformed_shape = @checker.candidate_report_shape(missing_metadata)
    assert_equal 'OBLIGATION_FIELDS_INVALID', malformed_shape.dig(:errors, 0, :code)
    stale_evidence = Marshal.load(Marshal.dump(RubyVow::EvidenceChecker.stringify(report)))
    stale_evidence['obligations'][0]['source_digest'] = 'f' * 64
    stale_shape = @checker.candidate_report_shape(stale_evidence)
    assert_equal 'STALE', stale_shape[:status]
    assert_equal 'OBLIGATION_EVIDENCE_STALE', stale_shape.dig(:errors, 0, :code)
    checked_id = report[:obligations].find { |item| item[:status] != 'UNKNOWN' }&.fetch(:id)
    if checked_id
      omitted_checked = Marshal.load(Marshal.dump(RubyVow::EvidenceChecker.stringify(report)))
      omitted_checked['checked_keys'].delete(checked_id)
      omitted_shape = @checker.candidate_report_shape(omitted_checked)
      assert_equal 'OBLIGATION_COVERAGE_MISMATCH', omitted_shape.dig(:errors, 0, :code)
    end
    assert_includes %w[SMT_VALID UNKNOWN], report[:status], report[:errors].inspect
    refute report.key?(:full_k_proof), 'ordinary Core candidate should not claim Full K assurance'
    assert_equal false, report[:independent_checker]
    assert_equal 'CANDIDATE_REPLAYED', report.dig(:candidate_replay, :status), report.dig(:candidate_replay).inspect
    assert_equal true, report.dig(:candidate_replay, :valid)
    assert_equal true, report[:translation_coverage_complete]
    assert_equal false, report[:translation_proved]
    assert_equal false, report[:translation_complete]
    assert_equal 'CANDIDATE_REPLAYED', report.dig(:translation_certificate_replay, :status), report.dig(:translation_certificate_replay).inspect
    assert_equal false, report.dig(:translation_certificate_replay, :promotion_eligible)
    assert_equal ['KERNEL_CHECKED'], report.dig(:translation_certificate_replay, :translation_bridge_checks).map { |item| item['status'] }
    assert_nil @checker.replay_translation(source, report)

    tampered_certificate = Marshal.load(Marshal.dump(report))
    tampered_certificate[:translation_certificates][0][:artifact][:bytes] += "# changed\n"
    rejected_certificate = RubyVow::Core.replay_translation_certificates(source, tampered_certificate)
    assert_equal 'K_CERTIFICATE_MISMATCH', rejected_certificate.dig(:errors, 0, :code)
    tampered_proof = Marshal.load(Marshal.dump(report))
    tampered_proof[:translation_certificates][0][:proof][:source] += "\n-- changed proof --"
    proof_digest = RubyVow::Core.canonical_json_material(tampered_proof[:translation_certificates][0].reject { |key, _value| key == :certificate_digest })
    tampered_proof[:translation_certificates][0][:certificate_digest] = Digest::SHA256.hexdigest(JSON.generate(proof_digest))
    rejected_proof = RubyVow::Core.replay_translation_certificates(source, tampered_proof)
    assert_equal 'K_CERTIFICATE_MISMATCH', rejected_proof.dig(:errors, 0, :code)
    tampered_metadata = Marshal.load(Marshal.dump(report))
    tampered_metadata[:translation_certificates][0][:scope] = 'generated_ast'
    rejected_metadata = RubyVow::Core.replay_translation_certificates(source, tampered_metadata)
    assert_equal 'K_CERTIFICATE_MISMATCH', rejected_metadata.dig(:errors, 0, :code)

    manifest = release_manifest(report)
    independent = @checker.replay_candidate(report: report, manifest: manifest)
    assert_equal 'CANDIDATE_REPLAYED', independent[:status], independent.inspect
    assert_equal false, independent[:promotion_eligible]
    assert independent[:replay_digest].match?(/\A[0-9a-f]{64}\z/)

    result = @checker.check(report: report, manifest: manifest)
    assert_equal 'UNKNOWN', result[:status], result.inspect
    assert_equal 'REPORT_NOT_PROVED', result.dig(:errors, 0, :code)
    tampered_manifest = Marshal.load(Marshal.dump(manifest))
    tampered_manifest[:generated_artifacts][0][:digest] = 'f' * 64
    tampered = @checker.replay_candidate(report: report, manifest: tampered_manifest)
    assert_equal 'GENERATED_ARTIFACT_MISMATCH', tampered.dig(:errors, 0, :code), tampered.inspect
    candidate_obligations = JSON.parse(JSON.generate(report[:obligations]))
    assert_nil @checker.replay_evidence(candidate_obligations, manifest)

    untrusted_claim = Marshal.load(Marshal.dump(report))
    untrusted_claim[:status] = 'PROVED'
    untrusted_claim[:complete] = true
    untrusted_claim[:independent_checker] = true
    untrusted_claim[:replay_result] = 'PROVED'
    no_approval = @checker.check(report: untrusted_claim, manifest: manifest, trusted_checker_digest: nil)
    assert_equal 'OBLIGATIONS_NOT_PROVED', no_approval.dig(:errors, 0, :code)

    omitted_target = @checker.check(report: report, manifest: manifest.merge(targets: []))
    assert_equal 'REPORT_NOT_PROVED', omitted_target.dig(:errors, 0, :code)

    changed_type = manifest[:allowed_axiom_types].dup
    changed_type[changed_type.keys.first] = 'unapproved changed axiom type'
    type_swap = @checker.check(report: report, manifest: manifest.merge(allowed_axiom_types: changed_type))
    assert_equal 'REPORT_NOT_PROVED', type_swap.dig(:errors, 0, :code)
  end

  def test_claimed_proof_without_external_signed_checker_approval_cannot_publish
    source = File.expand_path('../../examples/verified_withdraw.rbv', __dir__)
    report = RubyVow::Core.check(source, replay_candidate: true)
    manifest = release_manifest(report)
    claimed = Marshal.load(Marshal.dump(report))
    claimed[:status] = 'PROVED'
    claimed[:complete] = true
    claimed[:independent_checker] = true
    claimed[:replay_result] = 'PROVED'

    gated = @checker.check(report: claimed, manifest: manifest,
      trusted_checker_digest: claimed[:checker_digest],
      trusted_checker_approval_file: nil, trusted_checker_approval_sha256: nil,
      trusted_checker_approval_public_key_file: nil,
      trusted_checker_approval_public_key_sha256: nil)
    assert_equal 'UNKNOWN', gated[:status]
    assert_equal 'OBLIGATIONS_NOT_PROVED', gated.dig(:errors, 0, :code)
    assert_equal false, gated[:promotion_eligible]

    Dir.mktmpdir('rubyvow-t48-build-') do |directory|
      evidence = File.join(directory, 'claimed-report.json')
      build_manifest = File.join(directory, 'build-manifest.json')
      output = File.join(directory, 'published')
      File.write(evidence, JSON.generate(claimed))
      File.write(build_manifest, JSON.generate(manifest))
      code = nil
      stdout, = capture_io do
        code = RubyVow::CLI.build_verified({ verified: true, evidence: evidence,
          manifest: build_manifest, output: output, format: 'json' })
      end
      assert_equal 3, code, stdout
      refute File.exist?(output)
      assert_empty Dir.glob("#{output}.stage-*")
    end
  end

  def test_full_k_report_replays_and_stages_only_with_isolated_test_approval
    root = File.expand_path('../..', __dir__)
    Dir.mktmpdir('rubyvow-t48-release-checkout-') do |workspace|
      candidate = File.join(workspace, 'candidate')
      trusted = File.join(workspace, 'trusted')
      copy_isolated_release_checkout(root, candidate)
      FileUtils.mkdir_p(trusted)
      FileUtils.cp_r(File.join(candidate, 'examples'), trusted)
      commit_checkout(candidate)
      commit_checkout(trusted)
      source = File.join(candidate, 'examples', 'verified_withdraw.rbv')
      proof_code, proof_stdout, proof_stderr = run_isolated_cli(candidate, ['proof-report', source, '--format', 'json'])
      assert_equal 0, proof_code, "#{proof_stdout}\n#{proof_stderr}"
      report = deep_symbolize(JSON.parse(proof_stdout))
      assert_equal 'PROVED', report[:status], report[:errors].inspect
      assert_equal false, report[:promotion_eligible]
      assert report[:translation_checks].all? { |item| item[:status] == 'PROVED' && item[:bridge_status] == 'KERNEL_CHECKED' }
      manifest = release_manifest(report)

      trusted_inventory = @checker.enumerate_protected_sources(trusted, ['examples'])
      inventory_digest = RubyVow::Soundness::ProtectedSourceBaseline.inventory_digest(trusted_inventory)
      trusted_commit = git_head(trusted)
      inventory_doc = { 'schema' => 1, 'trusted_commit' => trusted_commit,
        'source_roots' => ['examples'], 'files' => trusted_inventory,
        'inventory_sha256' => inventory_digest }

      Dir.mktmpdir('rubyvow-t48-test-approval-') do |approval_dir|
        inventory_file = File.join(approval_dir, 'trusted-inventory.json')
        File.write(inventory_file, JSON.generate(inventory_doc))
        baseline = RubyVow::Soundness::ProtectedSourceBaseline.compare(
          trusted_root: trusted, candidate_root: candidate,
          trusted_commit: trusted_commit, candidate_commit: git_head(candidate),
          trusted_inventory: trusted_inventory, trusted_inventory_digest: inventory_digest,
          candidate_inventory: @checker.enumerate_protected_sources(candidate, ['examples']),
          candidate_inventory_digest: RubyVow::Soundness::ProtectedSourceBaseline.inventory_digest(
            @checker.enumerate_protected_sources(candidate, ['examples'])))
        assert baseline.fetch('valid'), baseline.inspect
        baseline_env = protected_baseline_environment(trusted, trusted_commit, inventory_file,
          inventory_digest, baseline.fetch('baseline_digest'))

        # These controls use the valid isolated baseline and preserve the
        # separate missing approval and missing Full-K rejection paths.
        missing_proof = Marshal.load(Marshal.dump(report))
        missing_proof.delete(:full_k_proof)
        with_env(baseline_env) do
          missing_approval = @checker.check(report: report, manifest: manifest,
            repository_root: candidate,
            trusted_checker_digest: report[:checker_digest], trusted_checker_approval_file: nil,
            trusted_checker_approval_sha256: nil, trusted_checker_approval_public_key_file: nil,
            trusted_checker_approval_public_key_sha256: nil)
          assert_equal 'TRUSTED_CHECKER_APPROVAL_PROVENANCE_MISSING', missing_approval.dig(:errors, 0, :code)
          missing_proof_result = @checker.check(report: missing_proof, manifest: manifest,
            repository_root: candidate, trusted_checker_digest: report[:checker_digest])
          assert_equal 'FULL_K_PROOF_MISSING', missing_proof_result.dig(:errors, 0, :code)
        end

        test_key = OpenSSL::PKey.generate_key('ED25519')
        payload = {
          'schema' => 1, 'status' => 'APPROVED', 'approval_id' => 'isolated-test-approval',
          'issuer' => 'isolated T48 test only', 'issued_at' => 'test-only', 'scope' => 'release_source',
          'checker_digest' => report[:checker_digest],
          'checker_manifest_digest' => @checker.checker_manifest_digest_for(candidate),
          'environment_digest' => report[:environment_digest], 'targets' => report[:target],
          'policy_digest' => report[:policy_digest], 'goal_digest' => report[:goal_digest],
          'expected_keys' => report[:expected_keys], 'source_manifest' => report[:input_manifest],
          'protected_source_baseline_digest' => baseline.fetch('baseline_digest')
        }
        signature = [test_key.sign(nil, @checker.canonical_json(payload))].pack('m0')
        approval_file = File.join(approval_dir, 'approval.json')
        public_key_file = File.join(approval_dir, 'public.pem')
        File.write(public_key_file, test_key.public_to_pem)
        File.write(approval_file, JSON.generate(payload.merge('signature' => signature)))
        evidence = File.join(approval_dir, 'report.json')
        manifest_path = File.join(approval_dir, 'manifest.json')
        options_file = File.join(approval_dir, 'build-options.json')
        output = File.join(approval_dir, 'published')
        File.write(evidence, JSON.generate(report))
        File.write(manifest_path, JSON.generate(manifest))
        File.write(options_file, JSON.generate({ verified: true, evidence: evidence,
          manifest: manifest_path, output: output, format: 'json' }))
        environment = baseline_env.merge(
          'RUBYVOW_TRUSTED_CHECKER_DIGEST' => report[:checker_digest],
          'RUBYVOW_TRUSTED_CHECKER_APPROVAL_FILE' => approval_file,
          'RUBYVOW_TRUSTED_CHECKER_APPROVAL_SHA256' => Digest::SHA256.file(approval_file).hexdigest,
          'RUBYVOW_TRUSTED_CHECKER_APPROVAL_PUBLIC_KEY_FILE' => public_key_file,
          'RUBYVOW_TRUSTED_CHECKER_APPROVAL_PUBLIC_KEY_SHA256' => Digest::SHA256.file(public_key_file).hexdigest)
        script = "require 'rubyvow'; require 'json'; opts = JSON.parse(File.read(ARGV.fetch(0))); exit RubyVow::CLI.build_verified(opts.transform_keys(&:to_sym))"
        build_stdout, build_stderr, build_status = Open3.capture3(environment, RbConfig.ruby,
          '-I', File.join(candidate, 'lib'), '-e', script, options_file, chdir: candidate)
        assert_equal 0, build_status.exitstatus, "#{build_stdout}\n#{build_stderr}"
        build = JSON.parse(build_stdout)
        assert_equal 'VERIFIED_BUILD_STAGED', build.fetch('status')
        assert_equal true, build.fetch('verified')
        assert File.file?(File.join(output, 'examples', 'verified_withdraw.rbv'))
        generated = manifest.fetch(:generated_artifacts).first
        assert_equal generated.fetch(:digest), Digest::SHA256.file(File.join(output, generated.fetch(:path))).hexdigest
      end
    end
  end

  def test_protected_baseline_enumerates_pinned_source_roots_independently_of_report_manifest
    Dir.mktmpdir('rubyvow-t48-baseline-') do |workspace|
      trusted = File.join(workspace, 'trusted')
      candidate = File.join(workspace, 'candidate')
      FileUtils.mkdir_p(File.join(trusted, 'public'))
      FileUtils.mkdir_p(File.join(candidate, 'public'))
      original = <<~RBV
        # rubyvow: 1
        class PublicEntry
          verified def self.value(x: Integer) -> Integer
            ensures result == x + 1
            x + 1
          end
        end
      RBV
      File.write(File.join(trusted, 'public', 'first.rbv'), original)
      File.write(File.join(candidate, 'public', 'first.rbv'), original)
      sidecar = "spec PublicEntry.value\nverified (x: Integer) -> Integer\n  ensures result == x + 1\nend\n"
      File.write(File.join(trusted, 'public', 'sidecar.rbvs'), sidecar)
      File.write(File.join(candidate, 'public', 'sidecar.rbvs'), sidecar)
      commit_checkout(trusted)
      commit_checkout(candidate)

      trusted_inventory = @checker.enumerate_protected_sources(trusted, ['public'])
      inventory_digest = RubyVow::Soundness::ProtectedSourceBaseline.inventory_digest(trusted_inventory)
      trusted_commit, = Open3.capture2('git', '-C', trusted, 'rev-parse', 'HEAD')
      inventory_doc = { 'schema' => 1, 'trusted_commit' => trusted_commit.strip,
        'source_roots' => ['public'], 'files' => trusted_inventory,
        'inventory_sha256' => inventory_digest }
      inventory_file = File.join(workspace, 'trusted-inventory.json')
      File.write(inventory_file, JSON.generate(inventory_doc))
      baseline = RubyVow::Soundness::ProtectedSourceBaseline.compare(
        trusted_root: trusted, candidate_root: candidate,
        trusted_commit: trusted_commit.strip, candidate_commit: git_head(candidate),
        trusted_inventory: trusted_inventory, trusted_inventory_digest: inventory_digest,
        candidate_inventory: trusted_inventory,
        candidate_inventory_digest: inventory_digest)
      source = File.join(candidate, 'public', 'first.rbv')
      sidecar_source = File.join(candidate, 'public', 'sidecar.rbvs')
      report = { 'target' => (baseline.fetch('candidate_targets') + ['PublicEntry.value']).uniq,
        'input_manifest' => [source, sidecar_source].map do |path|
          { 'path' => path, 'digest' => Digest::SHA256.file(path).hexdigest }
        end }
      environment = protected_baseline_environment(trusted, trusted_commit.strip, inventory_file,
        inventory_digest, baseline.fetch('baseline_digest'))

      with_env(environment) do
        valid = @checker.check_protected_source_baseline(report, candidate)
        assert_equal 'VALID', valid[:status], valid.inspect
        omitted_sidecar = Marshal.load(Marshal.dump(report))
        omitted_sidecar['input_manifest'].reject! { |item| item['path'].end_with?('.rbvs') }
        sidecar_omission = @checker.check_protected_source_baseline(omitted_sidecar, candidate)
        assert_equal 'PROTECTED_SOURCE_BASELINE_SOURCE_MISMATCH', sidecar_omission.dig(:errors, 0, :code)

        outside_source = File.join(workspace, 'outside.rbv')
        link_path = File.join(candidate, 'public', 'linked.rbv')
        File.write(outside_source, original)
        File.write(link_path, original)
        real_lstat = File.method(:lstat)
        symlink_stat = Object.new
        def symlink_stat.symlink? = true
        File.define_singleton_method(:lstat) do |path|
          path == link_path ? symlink_stat : real_lstat.call(path)
        end
        begin
          linked = @checker.check_protected_source_baseline(report, candidate)
        ensure
          File.define_singleton_method(:lstat, real_lstat)
        end
        assert_equal 'PROTECTED_SOURCE_BASELINE_INVALID', linked.dig(:errors, 0, :code)
        assert_match(/symlink/, linked.dig(:errors, 0, :message))
        File.delete(link_path)

        unapproved_pin = with_env('RUBYVOW_TRUSTED_SOURCE_BASELINE_DIGEST' => ('f' * 64)) do
          @checker.check_protected_source_baseline(report, candidate)
        end
        assert_equal 'PROTECTED_SOURCE_BASELINE_PIN_MISMATCH', unapproved_pin.dig(:errors, 0, :code)

        File.write(File.join(candidate, 'public', 'sidecar.rbvs'), sidecar.sub('x + 1', 'x'))
        commit_checkout(candidate)
        changed_sidecar = @checker.check_protected_source_baseline(report, candidate)
        assert_equal 'PROTECTED_SOURCE_SIDECAR_CHANGED', changed_sidecar.dig(:errors, 0, :code)
        File.write(File.join(candidate, 'public', 'sidecar.rbvs'), sidecar)
        commit_checkout(candidate)

        narrowed = original.sub('ensures result == x + 1', 'ensures result == x')
        File.write(source, narrowed)
        commit_checkout(candidate)
        narrowed_result = @checker.check_protected_source_baseline(report, candidate)
        assert_equal 'REJECTED', narrowed_result[:status]
        assert_equal 'PROTECTED_SOURCE_BASELINE_MISMATCH', narrowed_result.dig(:errors, 0, :code), narrowed_result.inspect
        assert_includes narrowed_result.dig(:protected_source_baseline, 'errors'), 'BASELINE_CLAUSE_DROPPED'

        File.write(source, original)
        commit_checkout(candidate)
        File.delete(source)
        commit_checkout(candidate)
        removed = @checker.check_protected_source_baseline(report, candidate)
        assert_equal 'REJECTED', removed[:status]
        assert_equal 'PROTECTED_SOURCE_ENTRY_INVENTORY_MISMATCH', removed.dig(:errors, 0, :code)

        File.write(source, original)
        commit_checkout(candidate)
        stale = with_env('RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_FILE_SHA256' => ('0' * 64)) do
          @checker.check_protected_source_baseline(report, candidate)
        end
        assert_equal 'PROTECTED_SOURCE_BASELINE_FILE_STALE', stale.dig(:errors, 0, :code)

        # This new public target is intentionally omitted from input_manifest.
        # Independent root enumeration must still detect it before proof replay.
        File.write(File.join(candidate, 'public', 'second.rbv'), original.sub('PublicEntry', 'OtherEntry'))
        commit_checkout(candidate)
        omitted = @checker.check_protected_source_baseline(report, candidate)
        assert_equal 'REJECTED', omitted[:status]
        assert_equal 'PROTECTED_SOURCE_ENTRY_INVENTORY_MISMATCH', omitted.dig(:errors, 0, :code)
        assert_match(/second\.rbv/, omitted.dig(:errors, 0, :message))
      end
    end
  end

  def with_env(values)
    previous = values.to_h { |key, _value| [key, ENV[key]] }
    values.each { |key, value| ENV[key] = value }
    yield
  ensure
    previous.each { |key, value| value.nil? ? ENV.delete(key) : ENV[key] = value }
  end

  def commit_checkout(directory)
    commands = [
      ['git', '-C', directory, 'init', '-q'],
      ['git', '-C', directory, 'config', 'user.email', 't48@example.invalid'],
      ['git', '-C', directory, 'config', 'user.name', 'T48 isolated fixture'],
      ['git', '-C', directory, 'add', '--all'],
      ['git', '-C', directory, 'commit', '-qm', 'isolated source fixture']
    ]
    commands.each do |command|
      _output, status = Open3.capture2e(*command)
      raise "isolated Git fixture failed: #{command.join(' ')}" unless status.success?
    end
  end

  def copy_isolated_release_checkout(source_root, destination_root)
    FileUtils.mkdir_p(destination_root)
    %w[lib lean bin examples].each do |directory|
      FileUtils.cp_r(File.join(source_root, directory), destination_root)
    end
  end

  def run_isolated_cli(root, arguments)
    script = "require 'rubyvow'; exit RubyVow::CLI.run(ARGV)"
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, '-I', File.join(root, 'lib'), '-e', script,
      *arguments, chdir: root)
    [status.exitstatus, stdout, stderr]
  end

  def git_head(directory)
    output, status = Open3.capture2('git', '-C', directory, 'rev-parse', 'HEAD')
    raise 'isolated Git fixture has no commit' unless status.success?
    output.strip
  end

  def protected_baseline_environment(trusted_root, trusted_commit, inventory_file, inventory_digest, baseline_digest)
    {
      'RUBYVOW_TRUSTED_SOURCE_BASELINE_ROOT' => trusted_root,
      'RUBYVOW_TRUSTED_SOURCE_BASELINE_COMMIT' => trusted_commit,
      'RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_FILE' => inventory_file,
      'RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_FILE_SHA256' => Digest::SHA256.file(inventory_file).hexdigest,
      'RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_SHA256' => inventory_digest,
      'RUBYVOW_TRUSTED_SOURCE_BASELINE_DIGEST' => baseline_digest
    }
  end

  def deep_symbolize(value)
    case value
    when Hash then value.to_h { |key, item| [key.to_sym, deep_symbolize(item)] }
    when Array then value.map { |item| deep_symbolize(item) }
    else value
    end
  end

  def test_scoped_approval_signature_is_verified_with_test_only_key
    source = File.expand_path('../../examples/verified_withdraw.rbv', __dir__)
    report = JSON.parse(JSON.generate(RubyVow::Core.check(source, replay_candidate: true)))
    root = File.expand_path('../..', __dir__)
    test_key = OpenSSL::PKey.generate_key('ED25519')
    payload = {
      'schema' => 1, 'status' => 'APPROVED', 'approval_id' => 'test-only-approval',
      'issuer' => 'isolated T48 test', 'issued_at' => 'test-only', 'scope' => 'release_source',
      'checker_digest' => report['checker_digest'],
      'checker_manifest_digest' => @checker.checker_manifest_digest_for(root),
      'environment_digest' => report['environment_digest'],
      'targets' => report['target'], 'policy_digest' => report['policy_digest'],
      'goal_digest' => report['goal_digest'], 'expected_keys' => report['expected_keys'],
      'source_manifest' => report['input_manifest']
    }
    signature = [test_key.sign(nil, @checker.canonical_json(payload))].pack('m0')

    Dir.mktmpdir('rubyvow-t48-test-key-') do |directory|
      approval_file = File.join(directory, 'approval.json')
      public_key_file = File.join(directory, 'test-only-public.pem')
      File.write(public_key_file, test_key.public_to_pem)
      File.write(approval_file, JSON.generate(payload.merge('signature' => signature)))
      options = { report: @checker.stringify(report), repository_root: root,
        checker_digest: report['checker_digest'], approval_file: approval_file,
        approval_sha256: Digest::SHA256.file(approval_file).hexdigest,
        public_key_file: public_key_file,
        public_key_sha256: Digest::SHA256.file(public_key_file).hexdigest }
      verified = @checker.external_checker_approval(**options)
      assert_equal 'VALID', verified[:status], verified.inspect
      assert_equal 'release_source', verified.dig(:approval, :scope)
      assert_equal payload['checker_manifest_digest'], verified.dig(:approval, :checker_manifest_digest)
      assert_equal payload['environment_digest'], verified.dig(:approval, :environment_digest)

      dependency_report = Marshal.load(Marshal.dump(@checker.stringify(report)))
      dependency_ids = dependency_report.fetch('obligations').map { |item| item.fetch('id') }
      dependency_report.fetch('obligations').last['dependency_ids'] = [dependency_ids.first]
      dependency_permissions = { dependency_ids.last => {} }
      dependency_manifest = { 'allowed_axiom_types' => RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES,
        'dependency_axiom_permissions' => dependency_permissions }
      dependency_permissions_digest = @checker.dependency_axiom_permissions_digest(
        dependency_report.fetch('obligations'), dependency_manifest)
      dependency_payload = payload.merge('dependency_axiom_permissions_digest' => dependency_permissions_digest)
      dependency_signature = [test_key.sign(nil, @checker.canonical_json(dependency_payload))].pack('m0')
      File.write(approval_file, JSON.generate(dependency_payload.merge('signature' => dependency_signature)))
      dependency_options = options.merge(report: dependency_report,
        dependency_axiom_permissions_digest: dependency_permissions_digest,
        approval_sha256: Digest::SHA256.file(approval_file).hexdigest)
      dependency_approval = @checker.external_checker_approval(**dependency_options)
      assert_equal 'VALID', dependency_approval[:status], dependency_approval.inspect
      assert_equal dependency_permissions_digest,
        dependency_approval.dig(:approval, :dependency_axiom_permissions_digest)

      omitted_dependency_digest = dependency_payload.reject { |key, _value| key == 'dependency_axiom_permissions_digest' }
      omitted_signature = [test_key.sign(nil, @checker.canonical_json(omitted_dependency_digest))].pack('m0')
      File.write(approval_file, JSON.generate(omitted_dependency_digest.merge('signature' => omitted_signature)))
      dependency_options[:approval_sha256] = Digest::SHA256.file(approval_file).hexdigest
      omitted_policy = @checker.external_checker_approval(**dependency_options)
      assert_equal 'TRUSTED_CHECKER_APPROVAL_INVALID', omitted_policy.dig(:errors, 0, :code)

      File.write(approval_file, JSON.generate(dependency_payload.merge('signature' => dependency_signature)))
      dependency_options[:approval_sha256] = Digest::SHA256.file(approval_file).hexdigest
      dependency_options[:dependency_axiom_permissions_digest] = '0' * 64
      tampered_policy = @checker.external_checker_approval(**dependency_options)
      assert_equal 'TRUSTED_CHECKER_APPROVAL_MISMATCH', tampered_policy.dig(:errors, 0, :code)

      wrong_environment = payload.merge('environment_digest' => 'f' * 64)
      File.write(approval_file, JSON.generate(wrong_environment.merge('signature' => signature)))
      options[:approval_sha256] = Digest::SHA256.file(approval_file).hexdigest
      environment_mismatch = @checker.external_checker_approval(**options)
      assert_equal 'TRUSTED_CHECKER_APPROVAL_MISMATCH', environment_mismatch.dig(:errors, 0, :code)

      wrong_scope = payload.merge('scope' => 'test_only')
      File.write(approval_file, JSON.generate(wrong_scope.merge('signature' => signature)))
      options[:approval_sha256] = Digest::SHA256.file(approval_file).hexdigest
      scope_mismatch = @checker.external_checker_approval(**options)
      assert_equal 'TRUSTED_CHECKER_APPROVAL_INVALID', scope_mismatch.dig(:errors, 0, :code)

      wrong_policy = payload.merge('policy_digest' => 'f' * 64)
      File.write(approval_file, JSON.generate(wrong_policy.merge('signature' => signature)))
      options[:approval_sha256] = Digest::SHA256.file(approval_file).hexdigest
      policy_mismatch = @checker.external_checker_approval(**options)
      assert_equal 'TRUSTED_CHECKER_APPROVAL_MISMATCH', policy_mismatch.dig(:errors, 0, :code)

      File.write(approval_file, JSON.generate(payload.merge('signature' => ["x" * 64].pack('m0'))))
      options[:approval_sha256] = Digest::SHA256.file(approval_file).hexdigest
      tampered = @checker.external_checker_approval(**options)
      assert_equal 'TRUSTED_CHECKER_APPROVAL_SIGNATURE_INVALID', tampered.dig(:errors, 0, :code)

      File.write(approval_file, JSON.generate(payload.merge('signature' => '%%%=')))
      options[:approval_sha256] = Digest::SHA256.file(approval_file).hexdigest
      malformed = @checker.external_checker_approval(**options)
      assert_equal 'TRUSTED_CHECKER_APPROVAL_INVALID', malformed.dig(:errors, 0, :code)
      [nil, '', '%%%=', 'AA=A', 'A==='].each do |bad_value|
        assert_raises(ArgumentError) { @checker.decode_signature(bad_value) }
      end
    end
  end

  def test_replayed_proof_cannot_be_replaced_with_a_different_claim
    source = File.expand_path('../../examples/verified_withdraw.rbv', __dir__)
    report = RubyVow::Core.check(source, replay_candidate: true)
    assert_includes %w[SMT_VALID UNKNOWN], report[:status], report[:errors].inspect
    refute_empty report[:obligations]
    item = report[:obligations].first
    item[:status] = 'PROVED'
    original_proof = item.dig(:evidence, :lean_source)
    refute_empty original_proof.to_s
    altered_proof = original_proof.sub(/^theorem rubyvow_post_1\b.*$/) do |line|
      line.sub(/^(theorem rubyvow_post_1\b.*\))\s*:\s.*?(?=\s:= by)/, '\1 : True')
    end
    refute_equal original_proof, altered_proof
    item[:evidence][:lean_source] = altered_proof
    item[:artifact_digest] = Digest::SHA256.hexdigest(item[:evidence][:lean_source])
    report[:proof_ref].find { |ref| ref[:obligation_id] == item[:id] }[:artifact_digest] = item[:artifact_digest]
    replay = RubyVow::EvidenceChecker.verify_isolated(source, report)
    refute replay[:valid]
    assert replay[:errors].any?
    manifest = release_manifest(report)
    rejected = @checker.check(report: report, manifest: manifest)
    assert_equal 'UNKNOWN', rejected[:status]
    assert_equal 'REPORT_NOT_PROVED', rejected.dig(:errors, 0, :code)
  end
end
