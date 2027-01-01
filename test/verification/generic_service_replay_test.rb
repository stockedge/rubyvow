# frozen_string_literal: true

require 'minitest/autorun'
require 'digest'
require 'json'
require 'tempfile'
require_relative '../../lib/rubyvow/core'
require_relative '../../lib/rubyvow/verification/generic_service_replay'

class GenericServiceReplayTest < Minitest::Test
  def test_reconstructs_conditional_service_and_specialized_method_obligations
    with_fixture do |path, manifest_path|
      report = RubyVow::Core.check(path)
      result = RubyVow::Verification::GenericServiceReplay.verify(path: path, report: report)
      assert_equal true, result[:valid], result.inspect
      assert_equal 'UNKNOWN', result[:decision]
      service = result[:expected_obligations].select { |item| item['scope'] == 'generic service instantiation' }
      assert_equal %w[effects guarantees laws preconditions termination], service.map { |item| item['id'].split(':').last }.sort, result.inspect
      assert service.all? { |item| item['status'] == 'CONDITIONAL' }
      assert result[:checked_keys].all? { |id| report[:checked_keys].include?(id) }
      assert File.file?(manifest_path)
    end
  end

  def test_rejects_forged_status_claim_reference_and_missing_obligation
    with_fixture do |path, _manifest_path|
      report = RubyVow::Core.check(path)
      service = report[:obligations].find { |item| item[:scope] == 'generic service instantiation' }

      forged_status = Marshal.load(Marshal.dump(report))
      forged_status[:obligations].find { |item| item[:id] == service[:id] }[:status] = 'PROVED'
      assert_rejected(path, forged_status, /GENERIC_SERVICE_STATUS_INVALID/)

      forged_claim = Marshal.load(Marshal.dump(report))
      forged_claim[:obligations].find { |item| item[:id] == service[:id] }[:claim] = 'T=Integer proves everything'
      assert_rejected(path, forged_claim, /GENERIC_SERVICE_CLAIM_MISMATCH/)

      forged_ref = Marshal.load(Marshal.dump(report))
      forged_ref[:proof_ref].find { |item| item[:obligation_id] == service[:id] }[:artifact_digest] = '0' * 64
      assert_rejected(path, forged_ref, /GENERIC_SERVICE_REFERENCE_MISMATCH/)

      missing = Marshal.load(Marshal.dump(report))
      missing[:obligations].reject! { |item| item[:id] == service[:id] }
      assert_rejected(path, missing, /GENERIC_SERVICE_OBLIGATION_COVERAGE/)
    end
  end

  def test_rejects_manifest_or_source_tampering_after_report_creation
    with_fixture do |path, manifest_path|
      report = RubyVow::Core.check(path)
      File.open(manifest_path, 'ab') { |file| file.write(" ") }
      assert_rejected(path, report, /GENERIC_INPUT_MANIFEST_MISMATCH/)

      File.write(manifest_path, JSON.generate(service_manifest))
      report = RubyVow::Core.check(path)
      File.binwrite(path, source_text.sub("  left - right\nend", "  left + right\nend"))
      assert_rejected(path, report, /GENERIC_INPUT_MANIFEST_MISMATCH/)
    end
  end

  def test_rejects_valid_but_unrelated_lean_comparator_and_forged_law_evidence
    with_fixture do |path, manifest_path|
      manifest = service_manifest
      operation = manifest.dig('bindings', 0, 'service', 'implementations', 'Integer', 'compare')
      operation.dig('law_evidence')['lean_source'] = <<~LEAN
        import Std
        def rubyvow_compare_Integer (x y : Int) : Int := 0
        theorem rubyvow_law_reflexivity (x : Int) : rubyvow_compare_Integer x x = 0 := by rfl
        theorem rubyvow_law_transitivity (x y z : Int)
            (hxy : rubyvow_compare_Integer x y ≤ 0) (hyz : rubyvow_compare_Integer y z ≤ 0) :
            rubyvow_compare_Integer x z ≤ 0 := by simp [rubyvow_compare_Integer]
      LEAN
      File.write(manifest_path, JSON.generate(manifest))
      report = RubyVow::Core.check(path)
      result = RubyVow::Verification::GenericServiceReplay.verify(path: path, report: report)
      assert result[:valid], result.inspect
      assert_equal 'UNKNOWN', result[:decision]
      row = report[:obligations].find { |item| item[:scope] == 'generic service instantiation' }
      assert_equal 'UNKNOWN', row[:status]

      forged_success = Marshal.load(Marshal.dump(report))
      forged_row = forged_success[:obligations].find { |item| item[:scope] == 'generic service instantiation' }
      forged_row[:status] = 'CONDITIONAL'
      forged_row[:basis] = 'conditional'
      forged_row[:evidence] = { 'lean_source' => operation.dig('law_evidence', 'lean_source') }
      forged_row[:artifact_digest] = Digest::SHA256.hexdigest(forged_row[:evidence]['lean_source'])
      rejected = RubyVow::Verification::GenericServiceReplay.verify(path: path, report: forged_success)
      refute rejected[:valid], rejected.inspect
    end
  end

  def test_missing_instantiation_is_unknown_and_rejects_attached_evidence
    with_fixture do |path, manifest_path|
      manifest = service_manifest
      manifest['bindings'] = []
      File.write(manifest_path, JSON.generate(manifest))
      report = RubyVow::Core.check(path)
      result = RubyVow::Verification::GenericServiceReplay.verify(path: path, report: report)
      assert result[:valid], result.inspect
      assert_equal ['.pick[T]:generic_service'], result[:expected_obligations].map { |item| item['id'] }
      assert_equal [], result[:checked_keys]

      forged = Marshal.load(Marshal.dump(report))
      unknown = forged[:obligations].find { |item| item[:id] == '.pick[T]:generic_service' }
      unknown[:evidence] = { 'lean_source' => 'theorem forged : True := by trivial' }
      unknown[:artifact_digest] = Digest::SHA256.hexdigest(unknown[:evidence]['lean_source'])
      rejected = RubyVow::Verification::GenericServiceReplay.verify(path: path, report: forged)
      refute rejected[:valid], rejected.inspect
      assert rejected[:errors].any? { |code| code.match?(/GENERIC_SERVICE_(?:CLAIM_MISMATCH|UNKNOWN_EVIDENCE_FORGED)/) }, rejected.inspect
    end
  end

  def test_stale_implementation_binding_keeps_an_unknown_row_and_rejects_omission
    with_fixture do |path, _manifest_path|
      File.binwrite(path, source_text.sub("  left - right\nend", "  left + right\nend"))
      report = RubyVow::Core.check(path)
      row = report[:obligations].find { |item| item[:id] == '.pick[Integer]:generic_service' }
      refute_nil row, report.inspect
      assert_equal 'UNKNOWN', row[:status]
      assert_equal ['GENERIC_SERVICE_IMPLEMENTATION_BINDING_MISMATCH'], row[:reason_codes]
      result = RubyVow::Verification::GenericServiceReplay.verify(path: path, report: report)
      assert result[:valid], result.inspect

      omitted = Marshal.load(Marshal.dump(report))
      omitted[:obligations].reject! { |item| item[:id] == row[:id] }
      rejected = RubyVow::Verification::GenericServiceReplay.verify(path: path, report: omitted)
      refute rejected[:valid], rejected.inspect
      assert_includes rejected[:errors], 'GENERIC_SERVICE_OBLIGATION_COVERAGE'
    end
  end

  private

  def assert_rejected(path, report, expected_code)
    result = RubyVow::Verification::GenericServiceReplay.verify(path: path, report: report)
    refute result[:valid], result.inspect
    assert result[:errors].any? { |code| code.match?(expected_code) }, result.inspect
  end

  def with_fixture
    Tempfile.create(['rubyvow-generic-replay-', '.rbv']) do |file|
      path = file.path
      manifest_path = path.sub(/\.rbv\z/, '.services.json')
      File.binwrite(path, source_text)
      File.write(manifest_path, JSON.generate(service_manifest))
      yield path, manifest_path
    ensure
      File.delete(manifest_path) if manifest_path && File.file?(manifest_path)
    end
  end

  def source_text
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

  def service_manifest
    source = source_text
    parsed = RubyVow::Frontend::Source.new('fixture.rbv', source).parse
    implementation = parsed.methods.find { |method| method[:target] == '.compare' }
    source_digest = Digest::SHA256.hexdigest(source.b)
    operation = {
      'parameters' => [{ 'name' => 'left', 'type' => 'Integer' }, { 'name' => 'right', 'type' => 'Integer' }],
      'return_type' => 'Integer', 'requires' => [], 'ensures' => ['result == left - right'],
      'effects' => { 'reads' => [], 'writes' => [], 'fails' => [] }, 'termination' => 'checked',
      'source_binding' => RubyVow::Core.generic_method_source_binding(implementation, source_digest),
      'law_evidence' => {
        'laws' => ['reflexivity', 'transitivity'], 'lean_function' => 'rubyvow_compare_Integer',
        'lean_source' => <<~LEAN
          import Std
          def rubyvow_compare_Integer (x y : Int) : Int := x - y
          theorem rubyvow_law_reflexivity (x : Int) : rubyvow_compare_Integer x x = 0 := by simp [rubyvow_compare_Integer]
          theorem rubyvow_law_transitivity (x y z : Int)
              (hxy : rubyvow_compare_Integer x y ≤ 0) (hyz : rubyvow_compare_Integer y z ≤ 0) :
              rubyvow_compare_Integer x z ≤ 0 := by unfold rubyvow_compare_Integer at *; omega
        LEAN
      }
    }
    { 'schema' => 1,
      'bindings' => [{ 'method_target' => '.pick', 'type_parameter' => 'T', 'type' => 'Integer',
        'service' => { 'name' => 'ComparableService', 'operation' => 'compare',
          'operations' => { 'compare' => {
            'parameters' => [{ 'name' => 'left', 'type' => 'T' }, { 'name' => 'right', 'type' => 'T' }],
            'return_type' => 'Integer', 'requires' => [], 'ensures' => ['result == left - right'],
            'effects' => { 'reads' => [], 'writes' => [], 'fails' => [] } } },
          'implementations' => { 'Integer' => { 'compare' => operation } } } }] }
  end
end
