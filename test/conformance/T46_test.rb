# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'

class T46SeparateGuaranteeClaimsTest < Minitest::Test
  def setup
    z3 = ENV['RUBYVOW_Z3']
    flunk 'T46 requires a real Z3 executable; set RUBYVOW_Z3' unless z3 && File.file?(z3)
  end

  def test_blocked_progress_is_unknown_and_unconstrained_recursion_is_refuted
    blocked = check(<<~RBV)
      # rubyvow: 1
      class T46Blocked
        total def self.wait_for_signal(n: Integer) -> Integer
          requires n >= 0
          ensures result == n
          sleep()
        end
      end
    RBV
    termination = blocked[:obligations].find { |item| item[:id].end_with?(':termination') }
    refute_nil termination
    assert_equal 'UNKNOWN', termination[:status]
    assert_includes termination[:reason_codes], 'BLOCKING_PROGRESS_UNPROVEN'

    recursive = check(<<~RBV)
      # rubyvow: 1
      class T46Recursive
        total def self.loop(n: Integer) -> Integer
          requires n >= 0
          decreases n
          ensures result == 0
          n > 0 ? loop(n) : 0
        end
      end
    RBV
    termination = recursive[:obligations].find { |item| item[:id].end_with?(':termination') }
    refute_nil termination
    assert_equal 'REFUTED', termination[:status]
    assert_equal 1, termination.dig(:counterexample, 'next_measure')
  end

  def test_finite_primitive_totality_has_a_kernel_checked_ir_proof_and_source_bound_exit_witness
    report = check(<<~RBV)
      # rubyvow: 1
      class T46Finite
        total def self.increment(value: Integer) -> Integer
          requires value >= 0
          ensures result == value + 1
          value + 1
        end
      end
    RBV
    termination = report[:obligations].find { |item| item[:id] == 'T46Finite.increment:termination' }
    refute_nil termination
    assert_equal 'CONDITIONAL', termination[:status]
    assert_equal 'ir', termination[:scope]
    assert_equal 'source', termination[:requested_scope]
    assert_equal true, termination.dig(:evidence, :lean_valid)
    witness = termination.dig(:evidence, :entry_exit_witness)
    assert_equal 'TESTED', witness[:status]
    assert_equal 'normal', witness[:exit]
    assert_equal 0, witness[:input]['value']
    assert_equal 1, witness[:value]
    assert_equal termination.dig(:evidence, :source_body_digest), witness[:body_digest]
    assert_equal report[:policy_digest], termination[:source_digest]
  end

  def test_finite_totality_never_accepts_empty_precondition_domain_or_unbounded_call
    contradictory = check(<<~RBV)
      # rubyvow: 1
      class T46EmptyDomain
        total def self.increment(value: Integer) -> Integer
          requires value > 0 && value < 0
          ensures result == value + 1
          value + 1
        end
      end
    RBV
    assert_equal 'ERROR', contradictory[:status], contradictory.inspect
    termination = contradictory[:obligations].find { |item| item[:id] == 'T46EmptyDomain.increment:termination' }
    refute_nil termination, contradictory.inspect
    assert_equal 'UNKNOWN', termination[:status]
    assert_includes termination[:reason_codes], 'CONTRADICTORY_PRECONDITION'

    external = check(<<~RBV)
      # rubyvow: 1
      class T46ExternalCall
        total def self.wait(value: Integer) -> Integer
          requires value >= 0
          ensures result == value
          wait(value)
        end
      end
    RBV
    termination = external[:obligations].find { |item| item[:id] == 'T46ExternalCall.wait:termination' }
    refute_nil termination, external.inspect
    assert_equal 'UNKNOWN', termination[:status]
    assert_includes termination[:reason_codes], 'BLOCKING_PROGRESS_UNPROVEN'
  end

  def test_totality_rejects_blocking_recursion_and_recursive_arity_mismatch
    blocked = check(<<~RBV)
      # rubyvow: 1
      class T46BlockedRecursion
        total def self.run(n: Integer) -> Integer
          requires n >= 0
          decreases n
          ensures result == 0
          n > 0 ? wait(n - 1) : 0
        end
      end
    RBV
    termination = blocked[:obligations].find { |item| item[:id] == 'T46BlockedRecursion.run:termination' }
    assert_equal 'UNKNOWN', termination[:status]
    assert_includes termination[:reason_codes], 'RECURSION_UNSUPPORTED'

    arity = check(<<~RBV)
      # rubyvow: 1
      class T46ArityMismatch
        total def self.run(n: Integer, value: Integer) -> Integer
          requires n >= 0
          decreases n
          ensures result == 0
          n > 0 ? run(n - 1) : 0
        end
      end
    RBV
    termination = arity[:obligations].find { |item| item[:id] == 'T46ArityMismatch.run:termination' }
    assert_equal 'UNKNOWN', termination[:status]
    assert_includes termination[:reason_codes], 'RECURSION_ARGUMENT_MISMATCH'
  end

  def test_total_direct_declared_exception_has_a_distinct_finite_exit_obligation
    report = check(<<~RBV)
      # rubyvow: 1
      class T46TotalException
        total def self.reject(value: Integer) -> Integer
          requires value >= 0
          fails ArgumentError
          ensures_on ArgumentError, value == old(value)
          raise ArgumentError
        end
      end
    RBV
    termination = report[:obligations].find { |item| item[:id] == 'T46TotalException.reject:termination' }
    refute_nil termination, report.inspect
    assert_equal 'CONDITIONAL', termination[:status]
    assert_equal 'declared_exception', termination.dig(:evidence, :exit)
    assert_equal 'ArgumentError', termination.dig(:evidence, :exception)
    assert_includes termination[:reason_codes], 'DIRECT_DECLARED_EXCEPTION_EXIT'
  end

  def test_normal_and_exception_guarantees_are_separate_and_no_raise_is_enforced
    exception = check(<<~RBV)
      # rubyvow: 1
      class T46Exception
        verified def self.reject(value: Integer) -> Integer
          fails ArgumentError
          ensures_on ArgumentError, value == old(value)
          raise ArgumentError
        end
      end
    RBV
    assert_equal 'SMT_VALID', exception[:status], exception.inspect
    assert_equal ['T46Exception.reject:ensures_on:ArgumentError:1'], exception[:obligations].map { |item| item[:id] }
    exception_witness = exception.dig(:obligations, 0, :evidence, :entry_exit_witness)
    assert_equal 'declared_exception', exception_witness[:exit]
    assert_equal 'ArgumentError', exception_witness[:exception]
    assert_equal 'TESTED', exception_witness[:status]
    exception_guarantees = exception[:guarantee_classifications].find { |item| item[:target] == 'T46Exception.reject' }
    refute_nil exception_guarantees
    assert_includes exception_guarantees[:not_requested], 'normal_contract'
    assert_equal 'SMT_VALID', exception_guarantees[:obligations].find { |item| item[:dimension] == 'exception_contract' }[:status]
    assert_equal 'UNKNOWN', exception_guarantees[:obligations].find { |item| item[:dimension] == 'effects' }[:status]

    no_raise = check(<<~RBV)
      # rubyvow: 1
      class T46NoRaise
        verified def self.increment(value: Integer) -> Integer
          no_raise
          ensures result == value + 1
          value + 1
        end
      end
    RBV
    assert_equal 'CONDITIONAL', no_raise[:status], no_raise.inspect
    assert_equal %w[T46NoRaise.increment:ensures:1 T46NoRaise.increment:no_raise], no_raise[:obligations].map { |item| item[:id] }.sort
    assert_equal 'CONDITIONAL', no_raise[:obligations].find { |item| item[:id].end_with?(':no_raise') }[:status]
    no_raise_guarantees = no_raise[:guarantee_classifications].find { |item| item[:target] == 'T46NoRaise.increment' }
    assert_equal 'CONDITIONAL', no_raise_guarantees[:obligations].find { |item| item[:dimension] == 'no_raise' }[:status]
    assert_equal 'UNKNOWN', no_raise_guarantees[:obligations].find { |item| item[:dimension] == 'type_safety' }[:status]

    violation = check(<<~RBV)
      # rubyvow: 1
      class T46NoRaiseViolation
        verified def self.fail(value: Integer) -> Integer
          no_raise
          ensures result == value
          raise ArgumentError
        end
      end
    RBV
    assert_equal 'ERROR', violation[:status], violation.inspect
    assert_includes violation[:errors].map { |error| error[:code] }, 'NO_RAISE_VIOLATION'
  end

  def test_contradictory_external_contract_has_no_feasible_exit_and_never_proves
    checker = RubyVow::Verification::Guarantees.new
    contradiction = checker.external_exit_feasibility(
      preconditions: ['input >= 0'], exits: ['result == 0 && result != 0'],
      variables: { 'input' => 'Integer', 'result' => 'Integer' }, id: 'External.call:exit_feasibility'
    )
    assert_equal 'UNKNOWN', contradiction[:status], contradiction.inspect
    assert_includes contradiction[:reason_codes], 'EXTERNAL_CONTRACT_NO_EXIT'

    feasible = checker.external_exit_feasibility(
      preconditions: ['input >= 0'], exits: ['result >= 0'],
      variables: { 'input' => 'Integer', 'result' => 'Integer' }, id: 'External.call:exit_feasibility'
    )
    assert_equal 'TESTED', feasible[:status], feasible.inspect
    assert_equal 'EXTERNAL_EXIT_WITNESS_ONLY', feasible[:reason_codes].first
    exit_witness = feasible.dig(:evidence, :feasible_exits, 0)
    assert_equal 'result >= 0', exit_witness[:exit]
    assert_equal 0, exit_witness.dig(:input, 'input')
    assert_equal 0, exit_witness.dig(:outcome, 'result')
    assert_match(/\A[0-9a-f]{64}\z/, feasible.dig(:evidence, :spec_digest))
  end

  def test_external_exit_witness_uses_large_z3_model_and_remains_tested
    checker = RubyVow::Verification::Guarantees.new
    feasible = with_stubbed_external_z3('((input 1000) (result 1000))') do
      checker.external_exit_feasibility(
        preconditions: ['input >= 1000'], exits: ['result == input && result >= 1000'],
        variables: { 'input' => 'Integer', 'result' => 'Integer' }, id: 'External.large:exit_feasibility'
      )
    end
    assert_equal 'TESTED', feasible[:status], feasible.inspect
    witness = feasible.dig(:evidence, :feasible_exits, 0)
    assert_operator witness.dig(:input, 'input'), :>=, 1000
    assert_equal witness.dig(:input, 'input'), witness.dig(:outcome, 'result')
    assert_equal 'bounded_witness_only', feasible[:assurance]
    refute_equal 'PROVED', feasible[:status]
  end

  def test_external_solver_sat_without_replay_witness_stays_unknown
    checker = RubyVow::Verification::Guarantees.new
    result = with_stubbed_external_z3('((input 0) (result 0))') do
      checker.external_exit_feasibility(
        preconditions: ['input >= 1000'], exits: ['result == input && result >= 1000'],
        variables: { 'input' => 'Integer', 'result' => 'Integer' }, id: 'External.no_replay:exit_feasibility'
      )
    end
    assert_equal 'UNKNOWN', result[:status]
    assert_includes result[:reason_codes], 'EXTERNAL_CONTRACT_REPLAY_CONFLICT'
  end

  def test_independent_guarantee_classification_does_not_promote_witnesses_or_cross_dimensions
    checker = RubyVow::Verification::Guarantees.new
    report = checker.classify(
      id_prefix: 'T46.classify',
      requested: { type_safety: true, normal_contract: true, exception_contract: true,
                   termination: true, effects: true, translation: false },
      evidence: {
        normal_contract: [{ id: 'normal:witness', status: 'TESTED' }],
        exception_contract: [bound_claim('exception:ensures_on', 'SMT_VALID')],
        termination: [{ id: 'termination', status: 'UNKNOWN' }],
        effects: [{ id: 'fails:ArgumentError', status: 'TESTED' }]
      }, validated_evidence_ids: ['exception:ensures_on']
    )
    by_dimension = report[:obligations].to_h { |item| [item[:dimension], item] }

    assert_equal %w[effects exception_contract normal_contract termination type_safety], by_dimension.keys.sort
    assert_equal 'UNKNOWN', by_dimension.fetch('type_safety')[:status]
    assert_equal 'UNKNOWN', by_dimension.fetch('normal_contract')[:status]
    assert_equal 'SMT_VALID', by_dimension.fetch('exception_contract')[:status]
    assert_equal 'UNKNOWN', by_dimension.fetch('termination')[:status]
    assert_equal 'UNKNOWN', by_dimension.fetch('effects')[:status]
    assert_equal %w[no_raise runtime_safety translation], report[:not_requested].sort
    refute_includes by_dimension.keys, 'translation'
  end

  def test_declared_exception_is_not_evidence_for_no_raise
    checker = RubyVow::Verification::Guarantees.new
    report = checker.classify(
      requested: { exception_contract: true, effects: true },
      evidence: { exception_contract: [bound_claim('fails:ArgumentError', 'CONDITIONAL')] },
      validated_evidence_ids: ['fails:ArgumentError']
    )
    by_dimension = report[:obligations].to_h { |item| [item[:dimension], item] }
    assert_equal 'CONDITIONAL', by_dimension.fetch('exception_contract')[:status]
    assert_equal 'UNKNOWN', by_dimension.fetch('effects')[:status]
    assert_equal ['GUARANTEE_EVIDENCE_MISSING'], by_dimension.fetch('effects')[:reason_codes]
  end

  def test_malformed_or_unbound_claims_cannot_be_dropped_or_counted_as_proofs
    checker = RubyVow::Verification::Guarantees.new
    report = checker.classify(
      requested: { normal_contract: true, exception_contract: true, unknown_dimension: true },
      evidence: {
        normal_contract: [{ id: 'valid', status: 'PROVED' }, 'PROVED'],
        exception_contract: ['PROVED']
      }
    )
    by_dimension = report[:obligations].to_h { |item| [item[:dimension], item] }
    assert_equal 'UNKNOWN', by_dimension.fetch('normal_contract')[:status]
    assert_equal ['GUARANTEE_EVIDENCE_MALFORMED'], by_dimension.fetch('normal_contract')[:reason_codes]
    assert_equal 'UNKNOWN', by_dimension.fetch('exception_contract')[:status]
    assert_equal ['unknown_dimension'], report[:unsupported_requests]
  end

  def test_status_label_without_source_and_spec_binding_is_not_proof_evidence
    checker = RubyVow::Verification::Guarantees.new
    report = checker.classify(
      requested: { normal_contract: true },
      evidence: { normal_contract: [{ id: 'T46.fake:ensures:1', status: 'PROVED' }] }
    )

    obligation = report[:obligations].fetch(0)
    assert_equal 'UNKNOWN', obligation[:status]
    assert_equal ['GUARANTEE_EVIDENCE_MALFORMED'], obligation[:reason_codes]
    assert_empty obligation[:evidence_ids]
  end

  def test_core_translation_guarantee_uses_its_certificate_bound_obligation
    report = check(<<~RBV)
      # rubyvow: 1
      class T46Translation
        verified def self.increment(value: Integer) -> Integer
          ensures result == value + 1
          value + 1
        end
      end
    RBV
    classification = report.dig(:guarantee_classifications, 0, :obligations).find do |item|
      item[:dimension] == 'translation'
    end
    translation_check = report.dig(:translation_checks, 0)
    certificate = report.dig(:translation_certificates, 0)

    refute_nil certificate, report.inspect
    assert_equal 'CONDITIONAL', translation_check[:status]
    assert_equal 'CONDITIONAL', classification[:status]
    assert_equal translation_check.dig(:obligations, 0, :id), classification[:evidence_ids].first
    assert_match(/\A[0-9a-f]{64}\z/, certificate[:certificate_digest])
  end

  def test_unrun_or_mismatched_translation_proof_stays_unknown
    report = check(<<~RBV, backend: :smt)
      # rubyvow: 1
      class T46NoTranslationProof
        verified def self.increment(value: Integer) -> Integer
          ensures result == value + 1
          value + 1
        end
      end
    RBV
    classification = report.dig(:guarantee_classifications, 0, :obligations).find do |item|
      item[:dimension] == 'translation'
    end
    assert_equal 'NOT_RUN', report.dig(:translation_checks, 0, :status)
    assert_equal 'UNKNOWN', classification[:status]
    assert_equal ['GUARANTEE_EVIDENCE_MISSING'], classification[:reason_codes]

    mismatched = RubyVow::Verification::Guarantees.new.classify(
      requested: { normal_contract: true }, source_digest: 'c' * 64,
      evidence: { normal_contract: [bound_claim('target:ensures:1', 'SMT_VALID')] },
      validated_evidence_ids: ['target:ensures:1']
    )[:obligations].first
    assert_equal 'UNKNOWN', mismatched[:status]
    assert_equal ['GUARANTEE_EVIDENCE_MALFORMED'], mismatched[:reason_codes]
  end

  def test_empty_or_arbitrary_proof_placeholders_and_mixed_keys_are_not_promoted
    checker = RubyVow::Verification::Guarantees.new
    base = { id: 'target:ensures:1', status: 'PROVED', source_digest: 'a' * 64,
      spec_digest: 'b' * 64, assurance: 'kernel_checked', basis: 'relative_to_tcb',
      artifact_digest: 'd' * 64, assumptions: [] }
    rows = [
      base.merge(evidence: {}),
      base.merge(evidence: { placeholder: true }),
      bound_claim('target:ensures:1', 'SMT_VALID').merge('status' => 'PROVED')
    ]
    rows.each do |row|
      result = checker.classify(requested: { normal_contract: true },
        evidence: { normal_contract: [row] }, validated_evidence_ids: ['target:ensures:1'])[:obligations].first
      assert_equal 'UNKNOWN', result[:status]
      assert_equal ['GUARANTEE_EVIDENCE_MALFORMED'], result[:reason_codes]
    end

    real_looking_but_unaccepted = base.merge(
      evidence: { lean_valid: true, lean_source: 'theorem fake : True := by trivial' },
      artifact_digest: Digest::SHA256.hexdigest('theorem fake : True := by trivial')
    )
    %w[PROVED Proved proved].each do |status|
      row = real_looking_but_unaccepted.merge(status: status)
      result = checker.classify(requested: { normal_contract: true },
        evidence: { normal_contract: [row] })[:obligations].first
      assert_equal 'UNKNOWN', result[:status]
      assert_equal ['GUARANTEE_EVIDENCE_MALFORMED'], result[:reason_codes]
    end
  end

  private

  def with_stubbed_external_z3(model_output)
    z3_class = RubyVow::Verification::Z3
    z3_original = z3_class.instance_method(:check_unsat)
    runner = RubyVow::Verification::ProcessRunner.singleton_class
    runner_original = RubyVow::Verification::ProcessRunner.method(:run)
    z3_class.define_method(:check_unsat) { |_script| { status: :sat, detail: 'stubbed SAT' } }
    runner.define_method(:run) do |_argv, input:, **_options|
      out = input.include?('(get-value') ? "sat\n#{model_output}\n" : "sat\n"
      status = Struct.new(:success?).new(true)
      { out: out, err: '', status: status, timeout: false }
    end
    yield
  ensure
    z3_class.define_method(:check_unsat, z3_original) if z3_class && z3_original
    runner.define_method(:run, runner_original) if runner && runner_original
  end

  def check(source, backend: nil)
    Dir.mktmpdir('rubyvow-t46') do |dir|
      path = File.join(dir, 'guarantees.rbv')
      File.write(path, "# rubyvow: 1\n#{source}")
      RubyVow::Core.check(path, backend: backend)
    end
  end

  def bound_claim(id, status)
    assurance, payload = if status == 'CONDITIONAL'
                           ['finite_expression_tcb', { body: 'value', calls: [] }]
                         else
                           ['solver_validated', { z3: { status: :unsat } }]
                         end
    {
      id: id, status: status,
      source_digest: 'a' * 64, spec_digest: 'b' * 64,
      assurance: assurance, basis: status == 'SMT_VALID' ? 'relative_to_tcb' : nil,
      assumptions: status == 'CONDITIONAL' ? ['finite expression model'] : [], evidence: payload
    }
  end
end
