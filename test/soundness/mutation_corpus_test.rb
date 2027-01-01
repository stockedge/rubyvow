# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require "pathname"
require_relative "../../lib/rubyvow"
require_relative "../../lib/rubyvow/evidence_checker"
require_relative "../../lib/rubyvow/consumers"
require_relative "../../lib/rubyvow/soundness/mutation_corpus"
require_relative "../../lib/rubyvow/lsp"
require_relative "../../lib/rubyvow/acceptance"
require_relative "../../lib/rubyvow/ledger"

class MutationCorpusSoundnessTest < Minitest::Test
  ROOT = File.expand_path("../..", __dir__)
  FIXTURES = File.join(__dir__, "fixtures")

  def setup
    @z3 = ENV["RUBYVOW_Z3"]
    flunk "set RUBYVOW_Z3 to an explicit Z3 executable" unless @z3 && File.file?(@z3)
    lean_default = File.join(ENV.fetch("USERPROFILE", ""), ".elan", "toolchains", "leanprover--lean4---v4.37.1", "bin", "lean.exe")
    lean = ENV["RUBYVOW_LEAN"]
    flunk "set RUBYVOW_LEAN or install the pinned Lean toolchain" unless (lean && File.file?(lean)) || File.file?(lean_default)
  end

  def test_f01_withdraw_addition_mutant_fires_and_matches_cruby_witness
    path = File.join(FIXTURES, "withdraw.rbv")
    report = RubyVow::Core.check(path)
    source = File.read(path)
    implementation = source.lines.map(&:strip).find { |line| line.match?(/\Abalance [+-] amount\z/) }
    refute_nil implementation, "withdraw mutant body was not reached in the fixture"
    runtime = Object.new
    runtime.define_singleton_method(:withdraw) { |balance, amount| eval(implementation, binding) }
    actual = runtime.withdraw(100, 30)
    expected = 100 - 30
    assert_equal 130, actual
    assert_equal 70, expected
    assert_equal "REFUTED", report[:status], report.inspect
    item = report.fetch(:obligations).find { |obligation| obligation[:status] == "REFUTED" }
    assert item, "checker produced no concrete refutation"
    counterexample = item.fetch(:counterexample)
    assert_equal counterexample.fetch("result"), runtime.withdraw(counterexample.fetch("balance"), counterexample.fetch("amount"))
    refute_equal counterexample.fetch("result"), counterexample.fetch("balance") - counterexample.fetch("amount")
    record("F01", observed: report[:status], rejected: item[:reason_codes],
      reason_codes: Array(item[:reason_codes]), statuses: [report[:status]],
      details: { "cruby_actual_100_30" => actual, "contract_expected_100_30" => expected,
        "counterexample" => item[:counterexample] })
  end

  def test_f02_deleted_early_return_is_named_by_independent_exit_inventory
    baseline = "def boundary(x)\n return 1 if x.nil?\n raise ArgumentError if x < 0\n x\nend\n"
    expected = RubyVow::EvidenceChecker.expected_exit_inventory(baseline).map { |item| item.fetch("key") }
    return_key = expected.find { |key| key.include?(":return@") }
    deleted_return = expected.reject { |key| key.include?(":return@") }
    checked = RubyVow::EvidenceChecker.verify_exit_inventory(baseline, deleted_return)
    refute checked.fetch("valid")
    assert checked.fetch("missing_keys").any? { |key| key.include?(":return@") }
    deleted_raise = expected.reject { |key| key.include?(":raise@") }
    raise_checked = RubyVow::EvidenceChecker.verify_exit_inventory(baseline, deleted_raise)
    refute raise_checked.fetch("valid")
    assert raise_checked.fetch("missing_keys").any? { |key| key.include?(":raise@") }
    record("F02", observed: checked.fetch("reason_codes"), rejected: checked.fetch("missing_keys"),
      reason_codes: checked.fetch("reason_codes"),
      controls: { "deleted_return_named" => checked.fetch("missing_keys").include?(return_key),
        "deleted_raise_named" => raise_checked.fetch("missing_keys").any? { |key| key.include?(":raise@") } },
      details: { "baseline_exit_count" => expected.length, "producer_exit_count" => deleted_return.length,
        "deleted_raise_key" => raise_checked.fetch("missing_keys").find { |key| key.include?(":raise@") } })
  end

  def test_f03_duplicate_missing_and_unregistered_targets_fail_independent_coverage
    path = File.join(FIXTURES, "identity.rbv")
    base = string_keys(RubyVow::Core.check(path))
    duplicate = Marshal.load(Marshal.dump(base))
    duplicate.fetch("obligations") << Marshal.load(Marshal.dump(duplicate.fetch("obligations").first))
    duplicate_result = RubyVow::EvidenceChecker.verify(path, duplicate)
    assert_includes duplicate_result.fetch(:errors), "OBLIGATION_DUPLICATE"

    missing = Marshal.load(Marshal.dump(base))
    missing["obligations"].clear
    missing_result = RubyVow::EvidenceChecker.verify(path, missing)
    assert_includes missing_result.fetch(:errors), "OBLIGATION_COVERAGE_MISMATCH"

    unregistered = Marshal.load(Marshal.dump(base))
    unregistered["target"] << "SoundnessControl.ghost"
    target_result = RubyVow::EvidenceChecker.verify(path, unregistered)
    assert_includes target_result.fetch(:errors), "TARGET_SET_MISMATCH"
    no_targets = Marshal.load(Marshal.dump(base))
    no_targets["target"] = []
    no_target_result = RubyVow::EvidenceChecker.verify(path, no_targets)
    assert_includes no_target_result.fetch(:errors), "TARGET_SET_MISMATCH"
    f03_codes = [duplicate_result, missing_result, target_result, no_target_result].flat_map { |item| item.fetch(:errors) }.map { |item| item.split(":", 2).first }.uniq
    record("F03", observed: [duplicate_result[:errors], missing_result[:errors], target_result[:errors], no_target_result[:errors]],
      reason_codes: f03_codes,
      rejected: %w[OBLIGATION_DUPLICATE OBLIGATION_COVERAGE_MISMATCH TARGET_SET_MISMATCH],
      details: { "baseline_obligations" => base.fetch("obligations").length,
        "duplicate_obligations" => duplicate.fetch("obligations").length, "missing_obligations" => missing.fetch("obligations").length,
        "unregistered_target" => "SoundnessControl.ghost" })
  end

  def test_f04_contract_and_theorem_substitution_is_rejected
    path = File.join(FIXTURES, "identity.rbv")
    base = string_keys(RubyVow::Core.check(path))
    independently_checked_positive = RubyVow::EvidenceChecker.verify(path, base)
    assert independently_checked_positive.fetch(:valid), independently_checked_positive.inspect
    original_id = base.fetch("obligations").first.fetch("id")
    assert_includes independently_checked_positive.fetch(:checked_keys), original_id
    changed_claim = Marshal.load(Marshal.dump(base))
    changed_claim.fetch("obligations").first["claim"] = "result == 0"
    claim_result = RubyVow::EvidenceChecker.verify(path, changed_claim)
    assert claim_result.fetch(:errors).any? { |item| item.start_with?("CLAIM_MISMATCH:") }
    ignored_result = Marshal.load(Marshal.dump(base))
    ignored_result.fetch("obligations").first["claim"] = "result == result"
    ignored_claim_result = RubyVow::EvidenceChecker.verify(path, ignored_result)
    assert ignored_claim_result.fetch(:errors).any? { |item| item.start_with?("CLAIM_MISMATCH:") }

    forged = Marshal.load(Marshal.dump(base))
    obligation = forged.fetch("obligations").first
    theorem_source = "import Std\ntheorem rubyvow_post_1 (n : Int) : True := by trivial\n"
    obligation["status"] = "PROVED"
    obligation.fetch("evidence")["lean_source"] = theorem_source
    obligation["artifact_digest"] = Digest::SHA256.hexdigest(theorem_source)
    theorem_sources = [theorem_source,
      "import Std\ntheorem rubyvow_post_1 (n : Int) : ∃ k : Int, k = n := ⟨n, rfl⟩\n"]
    theorem_errors = theorem_sources.map do |source|
      item_report = Marshal.load(Marshal.dump(forged))
      item = item_report.fetch("obligations").first
      item.fetch("evidence")["lean_source"] = source
      item["artifact_digest"] = Digest::SHA256.hexdigest(source)
      item_report["proof_ref"] = item_report.fetch("obligations").map do |proof_item|
        { "obligation_id" => proof_item.fetch("id"), "artifact_digest" => proof_item.fetch("artifact_digest") }
      end
      result = RubyVow::EvidenceChecker.verify(path, item_report)
      assert_includes result.fetch(:errors), "PROOF_KERNEL_REPLAY_FAILED:#{item.fetch('id')}"
      result.fetch(:errors)
    end
    f04_codes = [claim_result.fetch(:errors), ignored_claim_result.fetch(:errors), theorem_errors].flatten.map { |item| item.split(":", 2).first }.uniq
    record("F04", observed: [claim_result.fetch(:errors), ignored_claim_result.fetch(:errors), theorem_errors],
      reason_codes: f04_codes,
      rejected: %w[CLAIM_MISMATCH PROOF_KERNEL_REPLAY_FAILED],
      details: { "changed_contract_claim" => "result == 0", "replacement_theorem" => "rubyvow_post_1 : True" })
  end

  def test_f05_short_circuit_nullable_and_big_integer_mutations_have_concrete_differences
    checker = RubyVow::Verification::KCorrespondence.new
    short_source = "class KShort; def self.check(gate, flag); gate && flag; end; end"
    short = checker.check(short_source, target: "KShort.check", parameter_types: { "gate" => "Bool", "flag" => "Bool" },
      ir_override: "(gate || flag)")
    assert_equal "REFUTED", short.fetch(:status), short.inspect
    assert_equal false, short.dig(:obligations, 0, :counterexample, "source_result")
    refute_equal short.dig(:obligations, 0, :counterexample, "source_result"), short.dig(:obligations, 0, :counterexample, "ir_result")

    nullable_source = "class KNullable; def self.check(value); value == nil; end; end"
    nullable = checker.check(nullable_source, target: "KNullable.check", parameter_types: { "value" => "NilableInteger" },
      ir_override: "(value == false)")
    assert_equal "REFUTED", nullable.fetch(:status), nullable.inspect

    integer = 2**100
    source_result = integer + 1
    truncated_result = (integer + 1) % (2**64)
    refute_equal source_result, truncated_result
    assert_equal (1 << 100) + 1, source_result
    generated_mutant = "def checked(n); ((n + 1) & ((1 << 64) - 1)); end; puts checked(ARGV.fetch(0).to_i)"
    stdout, stderr, process = Open3.capture3(RbConfig.ruby, "-e", generated_mutant, integer.to_s)
    assert process.success?, stderr
    assert_equal truncated_result.to_s, stdout.strip
    record("F05", observed: [short.dig(:obligations, 0, :reason_codes), nullable.dig(:obligations, 0, :reason_codes),
      { "integer" => integer.to_s, "source_result" => source_result.to_s, "truncated_result" => stdout.strip }],
      reason_codes: (Array(short.dig(:obligations, 0, :reason_codes)) + Array(nullable.dig(:obligations, 0, :reason_codes))).uniq,
      statuses: [short.fetch(:status), nullable.fetch(:status)],
      rejected: "K_CORRESPONDENCE_MISMATCH", details: { "short_circuit_counterexample" => short.dig(:obligations, 0, :counterexample),
        "nil_false_counterexample" => nullable.dig(:obligations, 0, :counterexample), "bigint_bits" => 100 })
  end

  def test_f06_cycles_external_assumptions_and_no_entry_witness_do_not_pass
    cycle = RubyVow::DependencyClosure.dependency_graph([
      { "id" => "A", "dependency_ids" => ["B"] }, { "id" => "B", "dependency_ids" => ["A"] }
    ])
    assert_equal "REJECTED", cycle.fetch(:status)
    assert_equal "DEPENDENCY_CYCLE", cycle.dig(:errors, 0, :code)

    assumption = { "id" => "goal", "status" => "PROVED", "backend" => "lean", "assurance" => "kernel_checked",
      "basis" => "relative_to_tcb",
      "assumptions" => ["x > 0", "x <= 0"], "evidence" => { "used_axioms" => [], "approved_axiom_types" => {} } }
    policy = RubyVow::DependencyClosure.validate_axiom_policy([assumption], { "allowed_axiom_types" => {} })
    assert_equal "UNKNOWN", policy.fetch(:status)
    assert_equal "EXTERNAL_ASSUMPTIONS_PRESENT", policy.dig(:errors, 0, :code)
    assert_equal 3, RubyVow::CLI.adjudicate("status" => "PROVED", "obligations" => [])
    divergence = with_source("# rubyvow: 1\nclass DivergingControl\n verified def self.loop(n: Integer) -> Integer\n pure\n ensures result == n\n raise ArgumentError\n end\nend\n") do |path|
      RubyVow::Core.check(path)
    end
    assert_equal "ERROR", divergence[:status]
    assert_includes divergence.fetch(:reason_codes), "NO_NORMAL_EXIT"
    record("F06", observed: [cycle.dig(:errors, 0, :code), policy.dig(:errors, 0, :code),
      divergence.fetch(:reason_codes), "empty obligations exit 3"],
      reason_codes: [cycle.dig(:errors, 0, :code), policy.dig(:errors, 0, :code), *divergence.fetch(:reason_codes)].compact.uniq,
      statuses: [cycle.fetch(:status), policy.fetch(:status), divergence.fetch(:status)],
      rejected: %w[DEPENDENCY_CYCLE EXTERNAL_ASSUMPTIONS_PRESENT],
      details: { "cyclic_ids" => %w[A B], "contradictory_assumptions" => assumption.fetch("assumptions"),
        "no_normal_exit" => divergence.fetch(:reason_codes), "empty_obligations_exit" => 3 })
  end

  def test_f07_false_unsat_empty_output_and_timeout_never_prove
    path = File.join(FIXTURES, "withdraw.rbv")
    false_solver = Object.new
    false_solver.define_singleton_method(:check_unsat) { |_script| { status: :unsat, detail: "injected false UNSAT" } }
    report = with_stub(RubyVow::Verification::Z3, :new, -> { false_solver }) { RubyVow::Core.check(path) }
    assert_equal "UNKNOWN", report[:status]
    assert_includes report.fetch(:reason_codes), "SMT_DOMAIN_CONTRADICTS_WITNESS"
    false_unsat_exit = RubyVow::CLI.adjudicate(string_keys(report))
    assert_equal 4, false_unsat_exit

    success = Open3.capture3(RbConfig.ruby, "-e", "exit 0").last
    empty = { out: "", err: "", status: success, timeout: false }
    malformed_result = with_stub(RubyVow::Verification::ProcessRunner, :run, ->(*_args, **_kwargs) { empty }) do
      RubyVow::Verification::Z3.new.check_unsat("(assert false)")
    end
    assert_equal :unknown, malformed_result.fetch(:status)
    timed_out = with_stub(RubyVow::Verification::ProcessRunner, :run, ->(*_args, **_kwargs) { empty.merge(timeout: true) }) do
      RubyVow::Verification::Z3.new.check_unsat("(assert false)")
    end
    assert_equal :unknown, timed_out.fetch(:status)
    record("F07", observed: [report[:status], report.fetch(:reason_codes), malformed_result, timed_out],
      reason_codes: report.fetch(:reason_codes), statuses: [report.fetch(:status), malformed_result.fetch(:status).to_s.upcase, timed_out.fetch(:status).to_s.upcase],
      controls: { "empty_output_unknown" => malformed_result.fetch(:status) == :unknown,
        "timeout_unknown" => timed_out.fetch(:status) == :unknown,
        "false_unsat_exit4" => false_unsat_exit == 4 },
      rejected: "false UNSAT conflicts with concrete witness; malformed and timeout remain UNKNOWN",
      details: { "false_unsat_report_status" => report[:status], "false_unsat_exit" => false_unsat_exit,
        "false_unsat_reason_codes" => report.fetch(:reason_codes), "empty_stdout" => malformed_result.fetch(:status).to_s,
        "timeout" => timed_out.fetch(:status).to_s })
  end

  def test_f08_unapproved_axiom_and_changed_proof_artifact_are_rejected
    obligation = { "id" => "goal", "status" => "PROVED", "backend" => "lean", "assurance" => "kernel_checked",
      "basis" => "relative_to_tcb",
      "assumptions" => [], "axioms" => ["Hidden.bad"],
      "evidence" => { "used_axioms" => ["Hidden.bad"], "approved_axiom_types" => { "Hidden.bad" => "False" } } }
    axiom = RubyVow::DependencyClosure.validate_axiom_policy([obligation], { "allowed_axiom_types" => {} })
    assert_equal "REJECTED", axiom.fetch(:status)
    assert_equal "AXIOM_UNAPPROVED", axiom.dig(:errors, 0, :code)

    artifact = obligation.merge("artifact_digest" => Digest::SHA256.hexdigest("different proof"),
      "evidence" => { "lean_source" => "import Std\ntheorem hidden : True := by trivial\n", "used_axioms" => [], "approved_axiom_types" => {} })
    replay = RubyVow::DependencyClosure.replay_evidence([artifact], {})
    assert_equal "REJECTED", replay.fetch(:status)
    assert_equal "PROOF_ARTIFACT_TAMPERED", replay.dig(:errors, 0, :code)
    hidden = RubyVow::Verification::Lean.new.check("import Std\naxiom hidden : False\ntheorem dependent_false : False := hidden\n")
    refute hidden.fetch(:valid), hidden.fetch(:output)
    assert_match(/unapproved theorem axioms/, hidden.fetch(:output))
    native = RubyVow::Verification::Lean.new.check("import Std\ntheorem native_control : 0 = 0 := by native_decide\n")
    refute native.fetch(:valid), native.fetch(:output)
    assert native.fetch(:used_axioms).any? { |name| name.include?("native_decide") }
    foreign = RubyVow::Verification::Lean.new.check("import Std\nnamespace Foreign\naxiom propext : False\ntheorem false_from_foreign : False := propext\nend Foreign\n")
    refute foreign.fetch(:valid), foreign.fetch(:output)
    assert_includes foreign.fetch(:used_axioms), "Foreign.propext"
    f08_codes = [axiom.dig(:errors, 0, :code), replay.dig(:errors, 0, :code)].compact
    record("F08", observed: { "axiom_error" => axiom.dig(:errors, 0, :code),
      "artifact_error" => replay.dig(:errors, 0, :code), "native_axiom_names" => native.fetch(:used_axioms),
      "foreign_axiom_names" => foreign.fetch(:used_axioms) },
      reason_codes: f08_codes,
      controls: { "native_evaluation_axiom_rejected" => !native.fetch(:valid) && native.fetch(:used_axioms).any? { |name| name.include?("native_decide") },
        "foreign_same_name_axiom_rejected" => !foreign.fetch(:valid) && foreign.fetch(:used_axioms).include?("Foreign.propext") },
      rejected: %w[AXIOM_UNAPPROVED PROOF_ARTIFACT_TAMPERED], details: { "unapproved_axiom" => "Hidden.bad" })
  end

  def test_f09_stale_duplicate_and_truncated_reports_are_rejected
    path = File.join(FIXTURES, "identity.rbv")
    base = string_keys(RubyVow::Core.check(path))
    stale = Marshal.load(Marshal.dump(base))
    stale["checker_digest"] = "a" * 64
    stale_result = RubyVow::EvidenceChecker.verify(path, stale)
    assert_includes stale_result.fetch(:errors), "CHECKER_DIGEST_MISMATCH"

    duplicate = Marshal.load(Marshal.dump(base))
    duplicate.fetch("obligations") << Marshal.load(Marshal.dump(duplicate.fetch("obligations").first))
    duplicate_result = RubyVow::EvidenceChecker.verify(path, duplicate)
    assert_includes duplicate_result.fetch(:errors), "OBLIGATION_DUPLICATE"
    wrong_keys = Marshal.load(Marshal.dump(base))
    wrong_keys["expected_keys"] = ["unregistered:expected:key"]
    key_result = RubyVow::EvidenceChecker.verify(path, wrong_keys)
    assert_includes key_result.fetch(:errors), "EXPECTED_KEYS_MISMATCH"
    unknown_status_exit = RubyVow::CLI.adjudicate({ "status" => "UNRECOGNIZED", "obligations" => [] })
    refute_equal 0, unknown_status_exit
    assert_raises(JSON::ParserError) { JSON.parse('{"schema":3,"schema":3}', allow_duplicate_key: false) }
    assert_raises(JSON::ParserError) { JSON.parse('{"schema":3,"obligations":[', allow_duplicate_key: false) }
    record("F09", observed: [stale_result.fetch(:errors), duplicate_result.fetch(:errors), key_result.fetch(:errors),
      "duplicate JSON key rejected", "truncated JSON rejected", "unknown status nonzero"],
      reason_codes: (stale_result.fetch(:errors) + duplicate_result.fetch(:errors) + key_result.fetch(:errors) + %w[JSON_DUPLICATE_KEY_REJECTED JSON_TRUNCATION_REJECTED]).uniq,
      statuses: ["UNKNOWN"], controls: { "unknown_status_nonzero" => unknown_status_exit != 0 },
      rejected: %w[CHECKER_DIGEST_MISMATCH OBLIGATION_DUPLICATE],
      details: { "stale_checker_digest" => "a" * 64, "unknown_status_exit" => unknown_status_exit,
        "truncated_output" => "JSON parser rejection" })
  end

  def test_f10_changed_source_digest_blocks_promotion
    Dir.mktmpdir("rubyvow-f10") do |root|
      source = File.join(root, "input.rb")
      File.write(source, "def value; 1; end\n")
      digest = Digest::SHA256.file(source).hexdigest
      File.write(source, "def value; 2; end\n")
      error = assert_raises(ArgumentError) do
        RubyVow::DependencyClosure.normalize_sources([{ "path" => source, "digest" => digest }], File.realpath(root))
      end
      assert_match(/source digest mismatch/, error.message)
      first = File.join(root, "first.rb")
      second = File.join(root, "second.rb")
      File.write(first, "def value; 1; end\n")
      File.write(second, "def value; 2; end\n")
      mixed = RubyVow::DependencyClosure.validate_manifest(
        { "target" => ["Value.value"], "input_manifest" => [{ "path" => first, "digest" => Digest::SHA256.file(first).hexdigest }] },
        { "targets" => ["Value.value"], "source_manifest" => [{ "path" => second, "digest" => Digest::SHA256.file(second).hexdigest }],
          "expected_keys" => [], "allowed_axiom_types" => {} }, root)
      assert_equal "REJECTED", mixed.fetch(:status)
      assert_equal "SOURCE_MANIFEST_MISMATCH", mixed.dig(:errors, 0, :code)
      dependency = File.join(root, "dependency.gem")
      File.binwrite(dependency, "before dependency update")
      locked_dependency_digest = Digest::SHA256.file(dependency).hexdigest
      File.binwrite(dependency, "after dependency update")
      dependency_error = assert_raises(ArgumentError) do
        RubyVow::DependencyClosure.normalize_sources([{ "path" => dependency, "digest" => locked_dependency_digest }], File.realpath(root))
      end
      assert_match(/source digest mismatch/, dependency_error.message)
      evidence_path = File.join(root, "incomplete-evidence.json")
      manifest_path = File.join(root, "build-manifest.json")
      output_path = File.join(root, "staged")
      File.write(evidence_path, JSON.generate({ "schema" => 3, "status" => "UNKNOWN", "complete" => false, "obligations" => [] }))
      File.write(manifest_path, JSON.generate({ "schema" => 1, "artifact_kind" => "release_source", "synthetic_fixture" => false }))
      code = nil
      capture_io do
        code = RubyVow::CLI.build_verified({ verified: true, evidence: evidence_path, manifest: manifest_path,
          output: output_path, format: "json" })
      end
      assert_equal 3, code
      refute File.exist?(output_path)

      FileUtils.mkdir_p(File.join(ROOT, "work"))
      outcomes = nil
      changed_outcomes = nil
      run_race = lambda do |relative_source, output, before_release: nil|
        gate_ready = Queue.new
        gate_release = Queue.new
        emitted = Queue.new
        check_calls = Queue.new
        check_mutex = Mutex.new
        check_count = 0
        gate = lambda do |**_arguments|
          number = check_mutex.synchronize do
            check_count += 1
          end
          check_calls << number
          if number == 1
            gate_ready << true
            gate_release.pop(timeout: 5)
          end
          { status: "VALID", valid: true, dependency_closure: ["controlled-stage-race"], generated_artifacts: [], errors: [] }
        end
        emit = lambda do |payload, code, _format|
          emitted << [payload, code]
          code
        end
        opts = { verified: true, evidence: evidence_path, manifest: manifest_path,
          output: output, format: "json" }
        workers = []
        holder_finished = false
        race_result = nil
        with_stub(RubyVow::DependencyClosure, :check, gate) do
          with_stub(RubyVow::CLI, :emit, emit) do
            begin
              holder = Thread.new { RubyVow::CLI.build_verified(opts) }
              workers << holder
              gate_ready.pop(timeout: 5) || raise("publication holder did not reach dependency check")
              raise "holder check was not recorded" unless check_calls.pop(timeout: 5) == 1
              contender = Thread.new { RubyVow::CLI.build_verified(opts) }
              workers << contender
              loser = emitted.pop(timeout: 5) || raise("contending publisher did not return")
              raise "contender unexpectedly entered dependency checker" unless check_calls.empty?
              before_release&.call
              gate_release << true
              holder_result = emitted.pop(timeout: 5) || raise("publication holder did not finish")
              if before_release
                expected_calls = 1
              else
                raise "holder did not perform its pre-publication dependency recheck" unless check_calls.pop(timeout: 5) == 2
                expected_calls = 2
              end
              workers.each { |worker| worker.join(5) }
              raise "publication worker did not join" if workers.any?(&:alive?)
              holder_finished = true
              raise "checker call count changed" unless check_mutex.synchronize { check_count } == expected_calls
              race_result = [[loser.last, holder_result.last], [loser, holder_result]]
            ensure
              gate_release << true unless holder_finished
              workers.each { |worker| worker.join(5) }
              if workers.any?(&:alive?)
                workers.select(&:alive?).each(&:kill)
                workers.each(&:join)
                raise "publication race workers failed to stop before fixture cleanup"
              end
            end
          end
        end
        race_result
      end

      Dir.mktmpdir("rubyvow-f10-race-", File.join(ROOT, "work")) do |race_root|
        raced_source = File.join(race_root, "source.rb")
        File.write(raced_source, "module RaceInput; VALUE = 1; end\n")
        relative = Pathname.new(raced_source).relative_path_from(Pathname.new(ROOT)).to_s
        raced_digest = Digest::SHA256.file(raced_source).hexdigest
        File.write(evidence_path, JSON.generate({ "schema" => 3, "status" => "controlled-promotion-test" }))
        File.write(manifest_path, JSON.generate({ "schema" => 1, "artifact_kind" => "release_source",
          "source_manifest" => [{ "path" => relative, "digest" => raced_digest }], "generated_artifacts" => [] }))

        one_winner_path = File.join(race_root, "single-winner")
        _codes, outcomes = run_race.call(relative, one_winner_path)
        statuses = outcomes.map { |payload, _code| payload.fetch(:status) }
        assert_equal 1, statuses.count("VERIFIED_BUILD_STAGED"), statuses.inspect
        assert_equal 1, statuses.count("UNKNOWN"), statuses.inspect
        assert outcomes.any? { |payload, _code| payload.dig(:errors, 0, :code) == "BUILD_OUTPUT_LOCKED" }
        assert_equal "module RaceInput; VALUE = 1; end\n", File.read(File.join(one_winner_path, relative))
        assert_empty Dir.glob("#{one_winner_path}.stage-*")
        refute File.exist?("#{one_winner_path}.lock")

        changed_source = File.join(race_root, "changed.rb")
        File.write(changed_source, "module RaceInput; VALUE = 3; end\n")
        changed_relative = Pathname.new(changed_source).relative_path_from(Pathname.new(ROOT)).to_s
        changed_digest = Digest::SHA256.file(changed_source).hexdigest
        File.write(manifest_path, JSON.generate({ "schema" => 1, "artifact_kind" => "release_source",
          "source_manifest" => [{ "path" => changed_relative, "digest" => changed_digest }], "generated_artifacts" => [] }))
        changed_output = File.join(race_root, "changed-output")
        _codes, changed_outcomes = run_race.call(changed_relative, changed_output,
          before_release: -> { File.write(changed_source, "module RaceInput; VALUE = 4; end\n") })
        assert_equal 1, changed_outcomes.count { |payload, _code| payload.fetch(:status) == "UNKNOWN" }
        assert_equal 1, changed_outcomes.count { |payload, code| code == 2 && payload.dig(:errors, 0, :message).include?("build source digest changed") }
        refute File.exist?(changed_output)
        assert_empty Dir.glob("#{changed_output}.stage-*")
        refute File.exist?("#{changed_output}.lock")
      end
      race_observation = outcomes.map do |payload, race_code|
        { "status" => payload.fetch(:status), "exit_code" => race_code,
          "error_codes" => Array(payload.dig(:errors)).map { |error_item| error_item.fetch(:code) } }
      end
      changed_observation = changed_outcomes.map do |payload, race_code|
        { "status" => payload.fetch(:status), "exit_code" => race_code,
          "message" => payload.dig(:errors, 0, :message) }
      end
      record("F10", observed: [error.message, mixed.dig(:errors, 0, :code), dependency_error.message, race_observation, changed_observation],
        reason_codes: [
          ("SOURCE_DIGEST_MISMATCH" if error.message.include?("source digest mismatch")),
          mixed.dig(:errors, 0, :code),
          ("SOURCE_DIGEST_MISMATCH" if dependency_error.message.include?("source digest mismatch")),
          ("BUILD_SOURCE_DIGEST_CHANGED" if changed_outcomes.any? { |payload, _code| payload.dig(:errors, 0, :message).include?("build source digest changed") })
        ].compact.uniq,
        controls: { "one_concurrent_winner" => outcomes.count { |payload, _code| payload.fetch(:status) == "VERIFIED_BUILD_STAGED" } == 1,
          "post_gate_source_mutation_rejected" => changed_outcomes.count { |payload, code| code == 2 && payload.dig(:errors, 0, :message).include?("build source digest changed") } == 1 &&
            changed_outcomes.count { |payload, _code| payload.fetch(:status) == "UNKNOWN" && payload.dig(:errors, 0, :code) == "BUILD_OUTPUT_LOCKED" } == 1 },
        rejected: "one publisher holds the output lock, the contender is rejected, and source mutation blocks the holder before staging",
        details: { "path" => "input.rb", "digest_before_change" => digest,
          "digest_after_change" => Digest::SHA256.file(source).hexdigest, "mixed_run_rejected" => mixed.dig(:errors, 0, :code),
          "dependency_digest_changed" => true, "staging_created" => File.exist?(output_path),
          "concurrent_gate" => "DependencyClosure.check is stubbed VALID to isolate source staging race only",
          "race_result" => race_observation,
          "post_gate_mutation_result" => changed_observation,
          "post_gate_mutation" => "the locked publisher detects the changed source before staging; the contender is rejected by the lock" })
    end
  end

  def test_f11_cli_lsp_and_ci_views_fail_closed_on_non_proved_states
    outcomes = %w[CONDITIONAL STALE UNKNOWN SMT_VALID].to_h do |status|
      report = { "status" => status, "obligations" => [{ "id" => "item", "status" => status,
        "scope" => "test", "backend" => "test", "assurance" => "test", "basis" => "test", "source_digest" => "a", "spec_digest" => "b" }],
        "expected_keys" => ["item"], "checked_keys" => ["item"], "independent_checker" => true, "complete" => true }
      [status, { "exit_code" => RubyVow::CLI.adjudicate(report), "consumer" => RubyVow::Consumers.diagnostic(status) }]
    end
    outcomes.each do |_status, result|
      refute_equal 0, result.fetch("exit_code")
      assert_equal "warning", result.dig("consumer", "severity")
      refute_equal 0, result.dig("consumer", "exit_code")
    end
    lsp = RubyVow::LSP::Server.new(analyzer: ->(_path, _text) { { "status" => "STALE", "errors" => [] } })
    published = lsp.handle("textDocument/didOpen", "textDocument" => { "uri" => "file:///scratch/f11.rbv", "version" => 1,
      "text" => "class F11; end\n" })
    stale_diagnostic = published.dig("params", "diagnostics").find { |item| item.fetch("code") == "STALE" }
    refute_nil stale_diagnostic
    assert_equal 2, stale_diagnostic.fetch("severity")
    status = Struct.new(:exitstatus) { def success? = exitstatus.zero? }.new(0)
    ci = RubyVow::Acceptance.summarize_outputs("skip-control", ["test/soundness/mutation_corpus_test.rb"],
      [["1 runs, 1 assertions, 0 failures, 0 errors, 1 skips", "", status]])
    assert_equal "REFUTED", ci.fetch(:status)
    assert_equal 1, ci.fetch(:skipped)
    record("F11", observed: { "consumer_states" => outcomes, "lsp_stale" => stale_diagnostic,
      "ci_skip_status" => ci.fetch(:status), "ci_skips" => ci.fetch(:skipped) },
      statuses: outcomes.keys,
      controls: { "consumer_warning_nonzero" => outcomes.values.all? { |result| result.dig("consumer", "severity") == "warning" && result.dig("consumer", "exit_code") != 0 },
        "lsp_stale_warning" => stale_diagnostic && stale_diagnostic.fetch("severity") == 2,
        "ci_skip_rejected" => ci.fetch(:status) == "REFUTED" && ci.fetch(:skipped) == 1 },
      rejected: "CLI, LSP and CI views keep non-PROVED states and skips visible",
      details: { "statuses" => outcomes.keys, "no_success_exit" => true, "no_green_severity" => true })
  end

  def test_f12_positive_control_and_refuted_mutant_are_both_distinguished
    positive = RubyVow::Core.check(File.join(FIXTURES, "identity.rbv"))
    withdrawal_control = RubyVow::Core.check(File.join(FIXTURES, "withdraw_correct.rbv"))
    tenant_control = RubyVow::Core.check(File.join(ROOT, "test/fixtures/t12_rails_policy/specs/document_policy.rbv"))
    absolute_control = check_source(<<~RBV)
      # rubyvow: 1
      class SoundnessAbsolute
        verified def self.absolute(n: Integer) -> Integer
          pure
          ensures result >= 0
          ensures result == (n < 0 ? -n : n)
          n < 0 ? -n : n
        end
      end
    RBV
    short_circuit_control = check_source(<<~RBV)
      # rubyvow: 1
      class SoundnessShortCircuit
        verified def self.both(gate: Bool, flag: Bool) -> Bool
          pure
          ensures result == (gate && flag)
          gate && flag
        end
      end
    RBV
    exception_control = check_source(<<~RBV)
      # rubyvow: 1
      class SoundnessException
        verified def self.fail_if_called(n: Integer) -> Integer
          requires n >= 0
          fails ArgumentError
          ensures_on ArgumentError, n >= 0
          raise ArgumentError
        end
      end
    RBV
    nil_control = check_source(<<~RBV)
      # rubyvow: 1
      class SoundnessNilGuard
        verified def self.identity(value: Integer?) -> Integer
          requires value != nil
          ensures result == value
          value
        end
      end
    RBV
    huge = 2**100
    bigint_control = check_source(<<~RBV)
      # rubyvow: 1
      class SoundnessBigInteger
        verified def self.add_huge(n: Integer) -> Integer
          pure
          ensures result == n + #{huge}
          n + #{huge}
        end
      end
    RBV
    negative = RubyVow::Core.check(File.join(FIXTURES, "withdraw.rbv"))
    assert_includes %w[SMT_VALID PROVED], positive[:status]
    assert_includes %w[SMT_VALID PROVED], withdrawal_control[:status]
    assert_includes %w[SMT_VALID PROVED], tenant_control[:status]
    { absolute_control: absolute_control, short_circuit_control: short_circuit_control,
      exception_control: exception_control, nil_control: nil_control, bigint_control: bigint_control }.each do |name, report|
      assert_includes %w[SMT_VALID PROVED], report[:status], "#{name} was not accepted: #{report.inspect}"
    end
    assert_equal "REFUTED", negative[:status]
    refute_empty positive.fetch(:obligations)
    assert negative.fetch(:obligations).any? { |item| item[:status] == "REFUTED" }
    positive_reports = { "identity" => positive, "withdraw_control" => withdrawal_control,
      "tenant_control" => tenant_control, "absolute_control" => absolute_control,
      "short_circuit_control" => short_circuit_control, "exception_control" => exception_control,
      "nil_control" => nil_control, "bigint_control" => bigint_control }
    record("F12", observed: positive_reports.transform_values { |report| report[:status] }.merge("withdraw_mutant" => negative[:status]),
      statuses: positive_reports.values.map { |report| report[:status] } + [negative[:status]],
      controls: { "identity_accepted" => %w[SMT_VALID PROVED].include?(positive[:status]),
        "withdraw_control_accepted" => %w[SMT_VALID PROVED].include?(withdrawal_control[:status]),
        "tenant_control_accepted" => %w[SMT_VALID PROVED].include?(tenant_control[:status]),
        "absolute_control_accepted" => %w[SMT_VALID PROVED].include?(absolute_control[:status]),
        "short_circuit_control_accepted" => %w[SMT_VALID PROVED].include?(short_circuit_control[:status]),
        "exception_control_accepted" => %w[SMT_VALID PROVED].include?(exception_control[:status]),
        "nil_control_accepted" => %w[SMT_VALID PROVED].include?(nil_control[:status]),
        "bigint_control_accepted" => %w[SMT_VALID PROVED].include?(bigint_control[:status]) },
      rejected: "positive accepted by bounded checker status; negative has concrete REFUTED obligation",
      details: { "protected_replay_claimed" => false, "positive_statuses" => [positive[:status], withdrawal_control[:status], tenant_control[:status]],
        "negative_status" => negative[:status] })
  end

  def test_corpus_summary_does_not_mark_missing_mutations_complete
    record = RubyVow::Soundness::MutationCorpus.evidence("F01", observed: "control recorded",
      fired: true, rejected: "controlled evidence", details: { "fixture" => "F01" })
    summary = RubyVow::Soundness::MutationCorpus.summarize([record])
    assert_equal "INCOMPLETE", summary.fetch("status")
    assert_equal 1, summary.fetch("observed_count")
    assert_equal 11, summary.fetch("missing_ids").length
    assert_equal 12, summary.fetch("surviving_mutant_count")
    assert_equal RubyVow::Soundness::MutationCorpus::IDS, summary.fetch("surviving_mutant_ids")
    assert_equal false, summary.fetch("protected_replay_complete")
    assert_equal false, summary.fetch("general_soundness_theorem_replayed")
    assert_equal %w[target_code checker], summary.fetch("mutation_groups").keys
    assert_equal 2, summary.dig("mutation_groups", "target_code", "required_count")
    assert_equal 10, summary.dig("mutation_groups", "checker", "required_count")

    fabricated = RubyVow::Soundness::MutationCorpus::IDS.map do |id|
      RubyVow::Soundness::MutationCorpus.evidence(id, observed: "unknown", fired: true,
        rejected: "placeholder reason")
    end
    forged_summary = RubyVow::Soundness::MutationCorpus.summarize(fabricated)
    assert_equal "INCOMPLETE", forged_summary.fetch("status")
    assert_equal false, forged_summary.fetch("all_mutations_fired")
    assert_equal RubyVow::Soundness::MutationCorpus::IDS.length, forged_summary.fetch("reason_mismatches").length
    assert forged_summary.fetch("reason_mismatches").all? do |item|
      !item.fetch("missing_reason_codes").empty? || !item.fetch("missing_statuses").empty? || !item.fetch("missing_controls").empty?
    end
    fabricated.each { |item| item["category"] = "checker" }
    misclassified = RubyVow::Soundness::MutationCorpus.summarize(fabricated)
    assert_equal "INCOMPLETE", misclassified.fetch("status")
    assert_equal %w[F01 F05], misclassified.fetch("mutation_groups").fetch("target_code").fetch("required_ids")
    assert_equal false, misclassified.fetch("mutation_groups").fetch("target_code").fetch("complete")
    assert_equal 12, misclassified.fetch("surviving_mutant_count")
    assert_equal %w[F01 F05], misclassified.fetch("reason_mismatches").map { |item| item.fetch("id") } & %w[F01 F05]
    unexpected = fabricated + [fabricated.first.merge("id" => "F99")]
    assert_includes RubyVow::Soundness::MutationCorpus.summarize(unexpected).fetch("unexpected_ids"), "F99"
  end

  def test_summary_separates_program_mutants_from_verifier_faults_and_counts_survivors
    complete_records = RubyVow::Soundness::MutationCorpus::IDS.map do |id|
      definition = RubyVow::Soundness::MutationCorpus.case!(id)
      statuses = Array(definition[:required_statuses]) + Array(definition[:acceptable_statuses]).first(1)
      controls = Array(definition[:required_controls]).to_h { |name| [name, true] }
      RubyVow::Soundness::MutationCorpus.evidence(id, observed: "observed", fired: true, rejected: "rejected",
        reason_codes: Array(definition[:required_reason_codes]), statuses: statuses, controls: controls)
    end
    complete = RubyVow::Soundness::MutationCorpus.summarize(complete_records)
    assert_equal "FINITE_CONTROLS_TESTED", complete.fetch("status")
    assert_equal 2, complete.dig("detected_by_category", "program_mutations", "required_count")
    assert_equal 2, complete.dig("detected_by_category", "program_mutations", "detected_count")
    assert_equal 10, complete.dig("detected_by_category", "verifier_faults", "required_count")
    assert_equal 10, complete.dig("detected_by_category", "verifier_faults", "detected_count")
    assert_equal [], complete.fetch("surviving_mutant_ids")
    assert_equal 0, complete.fetch("surviving_mutant_count")

    survivor = complete_records.map(&:dup)
    survivor.find { |record| record.fetch("id") == "F01" }["mutation_fired"] = false
    failed = RubyVow::Soundness::MutationCorpus.summarize(survivor)
    assert_equal "INCOMPLETE", failed.fetch("status")
    assert_equal ["F01"], failed.fetch("surviving_mutant_ids")
    assert_equal 1, failed.dig("detected_by_category", "program_mutations", "detected_count")

    wrong_expected = complete_records.map(&:dup)
    wrong_expected.find { |record| record.fetch("id") == "F05" }["expected"] = "REFUTED"
    stale = RubyVow::Soundness::MutationCorpus.summarize(wrong_expected)
    assert_equal ["F05"], stale.fetch("surviving_mutant_ids")
  end

  def test_invalidation_and_recovery_use_isolated_scratch_evidence
    Dir.mktmpdir("rubyvow-failure-recovery") do |root|
      upstream_path = File.join(root, "upstream.json")
      downstream_path = File.join(root, "downstream.json")
      File.write(upstream_path, "reviewed evidence v1")
      File.write(downstream_path, "dependent evidence v1")
      items = [
        { "id" => "T01", "state" => "DONE", "depends_on" => [],
          "evidence" => { "path" => "upstream.json", "sha256" => Digest::SHA256.file(upstream_path).hexdigest } },
        { "id" => "T02", "state" => "DONE", "depends_on" => ["T01"],
          "evidence" => { "path" => "downstream.json", "sha256" => Digest::SHA256.file(downstream_path).hexdigest } }
      ]
      RubyVow::Ledger.refresh_stale!(items, root: root)
      assert_equal %w[DONE DONE], items.map { |item| item.fetch("state") }
      File.write(upstream_path, "mutated evidence v2")
      RubyVow::Ledger.refresh_stale!(items, root: root)
      assert_equal %w[STALE STALE], items.map { |item| item.fetch("state") }
      items[0]["state"] = "DONE"
      items[0].dig("evidence")["sha256"] = Digest::SHA256.file(upstream_path).hexdigest
      items[1]["state"] = "DONE"
      File.write(downstream_path, "replayed dependent evidence v2")
      items[1].dig("evidence")["sha256"] = Digest::SHA256.file(downstream_path).hexdigest
      RubyVow::Ledger.refresh_stale!(items, root: root)
      assert_equal %w[DONE DONE], items.map { |item| item.fetch("state") }
    end
  end

  private

  def string_keys(value)
    case value
    when Hash then value.to_h { |key, item| [key.to_s, string_keys(item)] }
    when Array then value.map { |item| string_keys(item) }
    else value
    end
  end

  def with_stub(owner, name, callable)
    singleton = owner.singleton_class
    local = singleton.instance_methods(false).include?(name.to_sym)
    original = singleton.instance_method(name) if local
    singleton.define_method(name, &callable)
    yield
  ensure
    if local
      singleton.define_method(name, original)
    elsif singleton.instance_methods(false).include?(name.to_sym)
      singleton.remove_method(name)
    end
  end

  def with_source(source)
    Dir.mktmpdir("rubyvow-soundness-source") do |directory|
      path = File.join(directory, "control.rbv")
      File.write(path, source)
      yield path
    end
  end

  def check_source(source)
    with_source(source) { |path| RubyVow::Core.check(path) }
  end

  def record(id, observed:, rejected:, reason_codes: [], statuses: [], controls: {}, details: {})
    evidence = RubyVow::Soundness::MutationCorpus.evidence(id, observed: observed,
      fired: true, rejected: rejected, reason_codes: reason_codes, statuses: statuses,
      controls: controls, details: details)
    assert evidence.fetch("mutation_fired"), id
    if (path = ENV["RUBYVOW_T54_EVIDENCE_FILE"]) && !path.empty?
      File.open(path, "ab") { |file| file.write(JSON.generate(evidence) + "\n") }
    end
    evidence
  end
end
