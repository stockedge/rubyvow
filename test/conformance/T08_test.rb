# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require 'json'
require 'digest'
require_relative '../../lib/rubyvow'

class T08ExplicitLeanProofTest < Minitest::Test
  def setup
    flunk 'T08 requires configured Z3 and Lean executables' unless ENV['RUBYVOW_Z3'] && ENV['RUBYVOW_LEAN']
    flunk 'T08 requires a real Z3 executable' unless File.file?(ENV['RUBYVOW_Z3'])
    flunk 'T08 requires a real Lean executable' unless File.file?(ENV['RUBYVOW_LEAN'])
  end

  def test_explicit_theorem_is_bound_to_the_source_contract_and_replayed
    with_fixture do |path, _lean_path|
      report = json_report(path)
      obligation = report.fetch('obligations').fetch(0)
      assert_equal 'PROVED', obligation.fetch('status')
      assert_includes obligation.dig('evidence', 'lean_source'), '@_root_.T08.identity n hpre'

      replay = RubyVow::EvidenceChecker.verify(path, report)
      assert replay.fetch(:valid), replay.fetch(:errors).inspect
      assert_includes replay.fetch(:checked_keys), obligation.fetch('id')
    end
  end

  def test_sidecar_mutation_is_rejected_even_when_report_digest_is_refreshed
    with_fixture do |path, lean_path|
      report = json_report(path)
      original = File.read(lean_path)
      File.write(lean_path, original.sub('n = n := by rfl', 'n = n + 1 := by omega'))
      rejected = RubyVow::EvidenceChecker.verify(path, report)
      refute rejected.fetch(:valid)
      assert rejected.fetch(:errors).any? { |error| error.start_with?('PROOF_EXPECTED_TYPE_UNSUPPORTED:') || error.start_with?('PROOF_KERNEL_REPLAY_FAILED:') }
    end
  end

  def test_refreshed_wrong_goal_binding_is_rejected_by_the_kernel
    with_fixture do |path, _lean_path|
      report = json_report(path)
      obligation = report.fetch('obligations').fetch(0)
      proof = obligation.dig('evidence', 'lean_source')
      forged = proof.sub(' : (n = n) := @_root_.T08.identity', ' : (n = n + 1) := @_root_.T08.identity')
      refute_equal proof, forged
      obligation.dig('evidence')['lean_source'] = forged
      obligation['artifact_digest'] = Digest::SHA256.hexdigest(forged)
      refresh_proof_refs!(report)
      rejected = RubyVow::EvidenceChecker.verify(path, report)
      refute rejected.fetch(:valid)
      assert rejected.fetch(:errors).any? { |error| error.start_with?('PROOF_KERNEL_REPLAY_FAILED:') }
    end
  end

  def test_explicit_theorem_cannot_import_an_unapproved_axiom
    with_fixture do |path, lean_path|
      File.write(lean_path, <<~LEAN)
        import Std
        namespace T08
        axiom unsafe_fact : False
        theorem identity (n : Int) (hpre : n >= (0 : Int)) : n = n := False.elim unsafe_fact
        end T08
      LEAN
      report = json_report(path)
      obligation = report.fetch('obligations').fetch(0)
      assert_equal 'UNKNOWN', obligation.fetch('status')
      assert_equal ['T08.unsafe_fact'], obligation.dig('evidence', 'used_axioms')
      rejected = RubyVow::EvidenceChecker.verify(path, report)
      refute rejected.fetch(:valid)
      assert rejected.fetch(:errors).any? { |error| error.start_with?('PROOF_KERNEL_REPLAY_FAILED:') }
    end
  end

  def test_missing_sidecar_never_claims_a_proof
    with_fixture do |path, lean_path|
      File.delete(lean_path)
      report = json_report(path)
      obligation = report.fetch('obligations').fetch(0)
      assert_equal 'UNKNOWN', obligation.fetch('status')
      assert_includes obligation.fetch('reason_codes'), 'EXPLICIT_PROOF_SOURCE_MISSING'
    end
  end

  def test_n_minus_one_recursive_call_has_a_checked_measure_obligation
    report = check_termination('countdown(n - 1)')
    termination = report[:obligations].find { |obligation| obligation[:id].end_with?(':termination') }
    refute_nil termination
    assert_equal 'SMT_VALID', termination[:status], termination.inspect
    assert_equal 'smt', termination[:backend]
    assert_includes termination.dig(:evidence, :lean_source), 'rubyvow_measure'
    assert_includes termination.dig(:evidence, :lean_source), 'rubyvow_callee_pre'
    assert_equal %w[Classical.choice Quot.sound propext], termination.dig(:evidence, :used_axioms).sort
    assert_equal %w[Classical.choice Quot.sound propext], termination.dig(:evidence, :approved_axiom_types).keys.sort
  end

  def test_recursive_call_without_decrease_is_refuted_with_model
    report = check_termination('countdown(n)')
    termination = report[:obligations].find { |obligation| obligation[:id].end_with?(':termination') }
    refute_nil termination
    assert_equal 'REFUTED', termination[:status]
    assert_equal 1, termination.dig(:counterexample, 'n')
    assert_equal 1, termination.dig(:counterexample, 'next_measure')
  end

  def test_recursive_call_that_breaks_callee_precondition_is_refuted
    report = check_termination('countdown(n - 1)', requires: ['n >= 2'])
    termination = report[:obligations].find { |obligation| obligation[:id].end_with?(':termination') }
    assert_equal 'REFUTED', termination[:status]
    assert_includes termination[:reason_codes], 'RECURSIVE_PRECONDITION_REFUTED'
  end

  private

  def with_fixture
    Dir.mktmpdir('rubyvow-t08') do |directory|
      path = File.join(directory, 'explicit.rbv')
      lean_path = File.join(directory, 'explicit.lean')
      File.write(path, <<~RBV)
        # rubyvow: 1
        class T08Explicit
          verified def self.identity(n: Integer) -> Integer
            pure
            requires n >= 0
            ensures result == n
            proof lean T08.identity
            n
          end
        end
      RBV
      File.write(lean_path, <<~LEAN)
        import Std
        namespace T08
        theorem identity (n : Int) (hpre : n >= (0 : Int)) : n = n := by rfl
        end T08
      LEAN
      yield path, lean_path
    end
  end

  def json_report(path)
    JSON.parse(JSON.generate(RubyVow::Core.check(path)))
  end

  def refresh_proof_refs!(report)
    report['proof_ref'] = report.fetch('obligations').filter_map do |obligation|
      digest = obligation['artifact_digest']
      { 'obligation_id' => obligation.fetch('id'), 'artifact_digest' => digest } if digest
    end
  end

  def check_termination(recursive_call, requires: ['n >= 0'])
    source = <<~RBV
      # rubyvow: 1
      class T08Recursion
        total def self.countdown(n: Integer) -> Integer
          #{requires.map { |requirement| "requires #{requirement}" }.join("\n        ")}
          decreases n
          ensures result == 0
          n > 0 ? #{recursive_call} : 0
        end
      end
    RBV
    Dir.mktmpdir('rubyvow-t08-termination') do |directory|
      path = File.join(directory, 'termination.rbv')
      File.write(path, source)
      RubyVow::Core.check(path)
    end
  end
end
