# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "stringio"
require_relative "../../lib/rubyvow/core"
require_relative "../../lib/rubyvow/cli"
require_relative "../../lib/rubyvow/verification/process_runner"

class T51SolverStatusAndConflictTest < Minitest::Test
  def test_smt_valid_conditional_and_proved_have_distinct_cli_outcomes
    assert_equal 3, RubyVow::CLI.adjudicate(report_for("SMT_VALID"))
    assert_equal 3, RubyVow::CLI.adjudicate(report_for("CONDITIONAL"))
    assert_equal 0, RubyVow::CLI.adjudicate(report_for("PROVED"))
  end

  def test_conditional_report_stays_visible_but_does_not_exit_successfully
    Dir.mktmpdir("rubyvow-t51-conditional") do |dir|
      path = File.join(dir, "conditional.rbv")
      File.write(path, "# test input\n")
      report = report_for("CONDITIONAL")
      core_singleton = RubyVow::Core.singleton_class
      original_check = core_singleton.instance_method(:check)
      core_singleton.define_method(:check) { |_source_path, **_options| report }
      prior_stdout = $stdout
      prior_quarantine_path = ENV["RUBYVOW_QUARANTINE_PATH"]
      quarantine_path = File.join(dir, "solver-quarantine.json")
      ENV["RUBYVOW_QUARANTINE_PATH"] = quarantine_path
      output = StringIO.new
      $stdout = output
      code = RubyVow::CLI.run(["verify", path, "--format", "json"])
      payload = JSON.parse(output.string)
      assert_equal 3, code
      assert_equal "CONDITIONAL", payload.fetch("status")
    ensure
      $stdout = prior_stdout if prior_stdout
      core_singleton.define_method(:check, original_check) if core_singleton && original_check
    end
  end

  def test_fake_unsat_conflicting_with_replayed_counterexample_is_isolated
    prior_stdout = nil
    prior_quarantine_path = ENV["RUBYVOW_QUARANTINE_PATH"]
    core_singleton = nil
    original_check = nil
    quarantine_path = nil
    Dir.mktmpdir("rubyvow-t51") do |dir|
      path = File.join(dir, "mutant.rbv")
      File.write(path, <<~RBV)
        # rubyvow: 1
        class T51Mutant
          verified def self.increment(n: Integer) -> Integer
            pure
            requires n >= 0
            ensures result == n
            n + 1
          end
        end
      RBV
      fake_solver = Object.new
      responses = [
        { status: :sat, detail: "fake solver reported satisfiable domain" },
        { status: :unsat, detail: "fault injection: false UNSAT for postcondition" }
      ]
      fake_solver.define_singleton_method(:check_unsat) { |_script| responses.shift || { status: :unknown, detail: "unexpected extra solver call" } }
      report = nil
      z3_class = RubyVow::Verification::Z3
      singleton = z3_class.singleton_class
      original_new = singleton.instance_method(:new)
      singleton.define_method(:new) { |**_options| fake_solver }
      begin
        report = RubyVow::Core.check(path)
      ensure
        singleton.define_method(:new, original_new)
      end
      obligation = report[:obligations].fetch(0)
      assert_equal "UNKNOWN", obligation[:status]
      assert_equal ["SOLVER_REPLAY_CONFLICT"], obligation[:reason_codes]
      assert_equal 0, obligation.dig(:counterexample, "n")
      assert_equal 4, RubyVow::CLI.adjudicate(RubyVow::CLI.stringify_keys(report))
      core_singleton = RubyVow::Core.singleton_class
      original_check = core_singleton.instance_method(:check)
      core_singleton.define_method(:check) { |_source_path, **_options| report }
      prior_stdout = $stdout
      quarantine_path = File.join(dir, "solver-quarantine.json")
      ENV["RUBYVOW_QUARANTINE_PATH"] = quarantine_path
      output = StringIO.new
      $stdout = output
      code = RubyVow::CLI.run(["verify", path, "--format", "json"])
      payload = JSON.parse(output.string)
      assert_equal 4, code
      assert_equal "ERROR", payload.fetch("status")
      assert_equal "QUARANTINED", payload.dig("quarantine", "status")
      assert_equal true, payload.dig("quarantine", "persisted")
      assert_equal [obligation[:id]], payload.dig("quarantine", "obligation_ids")
      assert_equal "INVALIDATION_PLANNED", payload.dig("quarantine", "recovery_invalidation", "status")
      assert_equal "CHECKER_WIDE", payload.dig("quarantine", "recovery_invalidation", "impact")
      assert_equal "SUPPLIED_OBLIGATION_INVENTORY", payload.dig("quarantine", "recovery_invalidation", "scope")
      assert_equal true, payload.dig("quarantine", "recovery_invalidation", "followup_required")
      assert_equal [obligation[:id]], payload.dig("quarantine", "recovery_invalidation", "stale_ids")
      assert File.file?(quarantine_path)
      assert_equal :unknown, RubyVow::Verification::Z3.new.check_unsat("(set-logic ALL)")[:status]
    ensure
      $stdout = prior_stdout if prior_stdout
      prior_quarantine_path ? ENV["RUBYVOW_QUARANTINE_PATH"] = prior_quarantine_path : ENV.delete("RUBYVOW_QUARANTINE_PATH")
      core_singleton.define_method(:check, original_check) if core_singleton && original_check
    end
  end

  def test_termination_solver_unsat_conflicting_with_concrete_measure_witness_is_quarantined
    Dir.mktmpdir("rubyvow-t51-termination-conflict") do |dir|
      responses = [
        { status: :sat, detail: "satisfiable entry domain" },
        { status: :sat, detail: "recursive branch is reachable" },
        { status: :unsat, detail: "fault injection: false UNSAT for recursive callee precondition" }
      ]
      fake_solver = Object.new
      fake_solver.define_singleton_method(:check_unsat) do |_script|
        responses.shift || { status: :unknown, detail: "unexpected extra solver call" }
      end
      z3_class = RubyVow::Verification::Z3
      z3_singleton = z3_class.singleton_class
      original_new = z3_singleton.instance_method(:new)
      z3_singleton.define_method(:new) { |**_options| fake_solver }
      method = {
        target: "T51Termination.count", name: "count",
        body: "n > 0 ? count(n - 2) : 0",
        params: [{ name: "n", type: "Integer" }],
        clauses: [{ kind: "requires", text: "n >= 0" }, { kind: "decreases", text: "n" }]
      }
      begin
        obligation = RubyVow::Verification::Termination.new(method, "source-digest").run.fetch(0)
      ensure
        z3_singleton.define_method(:new, original_new)
      end
      assert_equal "UNKNOWN", obligation[:status]
      assert_equal ["SOLVER_REPLAY_CONFLICT"], obligation[:reason_codes]
      assert_equal 1, obligation.dig(:counterexample, "n")
      assert_equal 4, RubyVow::CLI.adjudicate("obligations" => [obligation])

      report = { status: "UNKNOWN", obligations: [obligation] }
      core_singleton = RubyVow::Core.singleton_class
      original_check = core_singleton.instance_method(:check)
      core_singleton.define_method(:check) { |_source_path, **_options| report }
      source_path = File.join(dir, "source.rbv")
      File.write(source_path, "# test source\n")
      prior_stdout = $stdout
      prior_quarantine_path = ENV["RUBYVOW_QUARANTINE_PATH"]
      ENV["RUBYVOW_QUARANTINE_PATH"] = File.join(dir, "quarantine.json")
      output = StringIO.new
      $stdout = output
      code = RubyVow::CLI.run(["verify", source_path, "--format", "json"])
      payload = JSON.parse(output.string)
      assert_equal 4, code
      assert_equal "QUARANTINED", payload.dig("quarantine", "status")
      assert File.file?(ENV.fetch("RUBYVOW_QUARANTINE_PATH"))
    ensure
      $stdout = prior_stdout if prior_stdout
      prior_quarantine_path ? ENV["RUBYVOW_QUARANTINE_PATH"] = prior_quarantine_path : ENV.delete("RUBYVOW_QUARANTINE_PATH")
      core_singleton.define_method(:check, original_check) if core_singleton && original_check
    end
  end

  def test_termination_domain_solver_unsat_conflicting_with_entry_witness_is_quarantined
    method = {
      target: "T51Termination.domain", name: "domain",
      body: "n > 0 ? domain(n - 1) : 0",
      params: [{ name: "n", type: "Integer" }],
      clauses: [{ kind: "requires", text: "n >= 0" }, { kind: "decreases", text: "n" }]
    }
    obligation = termination_with_solver(method, [{ status: :unsat, detail: "fault injection: false empty domain" }])
    assert_equal "UNKNOWN", obligation[:status]
    assert_equal ["SOLVER_REPLAY_CONFLICT"], obligation[:reason_codes]
    assert_equal 4, RubyVow::CLI.adjudicate("obligations" => [obligation])
  end

  def test_termination_measure_solver_unsat_conflicting_with_counterexample_is_quarantined
    method = {
      target: "T51Termination.measure", name: "measure",
      body: "n > 0 ? measure(n - 2) : 0",
      params: [{ name: "n", type: "Integer" }],
      clauses: [{ kind: "decreases", text: "n" }]
    }
    obligation = termination_with_solver(method, [
      { status: :sat, detail: "satisfiable entry domain" },
      { status: :sat, detail: "recursive branch is reachable" },
      { status: :unsat, detail: "callee precondition is true" },
      { status: :unsat, detail: "fault injection: false UNSAT for decreasing measure" }
    ])
    assert_equal "UNKNOWN", obligation[:status]
    assert_equal ["SOLVER_REPLAY_CONFLICT"], obligation[:reason_codes]
    assert_equal 1, obligation.dig(:counterexample, "n")
    assert_equal 4, RubyVow::CLI.adjudicate("obligations" => [obligation])
  end

  def test_empty_successful_solver_output_is_unknown
    with_process_result(out: "", err: "", success: true, timeout: false) do
      result = RubyVow::Verification::Z3.new.check_unsat("(set-logic ALL)")
      assert_equal :unknown, result[:status]
      assert_equal 3, RubyVow::CLI.adjudicate(report_for("UNKNOWN"))
    end
  end

  def test_mixed_solver_status_lines_are_unknown
    with_process_result(out: "unsat\nsat\n", err: "", success: true, timeout: false) do
      result = RubyVow::Verification::Z3.new.check_unsat("(set-logic ALL)")
      assert_equal :unknown, result[:status]
      assert_match(/expected exactly one status line/, result[:detail])
    end
  end

  def test_solver_timeout_is_unknown_and_not_a_proof
    with_process_result(out: "unsat\n", err: "", success: true, timeout: true) do
      result = RubyVow::Verification::Z3.new.check_unsat("(set-logic ALL)")
      assert_equal :unknown, result[:status]
      assert_match(/timed out/, result[:detail])
      assert_equal 3, RubyVow::CLI.adjudicate(report_for("UNKNOWN"))
    end
  end

  def test_persistent_quarantine_is_bound_to_solver_binary_digest
    Dir.mktmpdir("rubyvow-t51-quarantine") do |dir|
      solver_a = File.join(dir, "z3-a.exe")
      solver_b = File.join(dir, "z3-b.exe")
      marker = File.join(dir, "quarantine.json")
      File.write(solver_a, "fake solver A")
      File.write(solver_b, "fake solver B")
      old_solver = ENV["RUBYVOW_Z3"]
      old_marker = ENV["RUBYVOW_QUARANTINE_PATH"]
      ENV["RUBYVOW_Z3"] = solver_a
      ENV["RUBYVOW_QUARANTINE_PATH"] = marker
      assert RubyVow::Verification::Quarantine.record(reason_code: "SOLVER_REPLAY_CONFLICT")
      assert RubyVow::Verification::Quarantine.record(reason_code: "SOLVER_REPLAY_CONFLICT")
      assert_equal 2, JSON.parse(File.read(marker)).dig("solvers", 0, "incidents").length
      assert RubyVow::Verification::Quarantine.quarantined?
      ENV["RUBYVOW_Z3"] = solver_b
      refute RubyVow::Verification::Quarantine.quarantined?
    ensure
      old_solver ? ENV["RUBYVOW_Z3"] = old_solver : ENV.delete("RUBYVOW_Z3")
      old_marker ? ENV["RUBYVOW_QUARANTINE_PATH"] = old_marker : ENV.delete("RUBYVOW_QUARANTINE_PATH")
    end
  end

  def test_malformed_quarantine_entry_blocks_solver_use
    Dir.mktmpdir("rubyvow-t51-malformed-quarantine") do |dir|
      marker = File.join(dir, "quarantine.json")
      File.write(marker, JSON.generate(schema: 1, solvers: ["not-a-solver-entry"]))
      old_marker = ENV["RUBYVOW_QUARANTINE_PATH"]
      ENV["RUBYVOW_QUARANTINE_PATH"] = marker
      assert RubyVow::Verification::Quarantine.quarantined?
      result = RubyVow::Verification::Z3.new.check_unsat("(set-logic ALL)")
      assert_equal :unknown, result[:status]
      assert_match(/quarantined/, result[:detail])
    ensure
      old_marker ? ENV["RUBYVOW_QUARANTINE_PATH"] = old_marker : ENV.delete("RUBYVOW_QUARANTINE_PATH")
    end
  end

  private

  def termination_with_solver(method, responses)
    solver = Object.new
    solver.define_singleton_method(:check_unsat) do |_script|
      responses.shift || { status: :unknown, detail: "unexpected extra solver call" }
    end
    singleton = RubyVow::Verification::Z3.singleton_class
    original_new = singleton.instance_method(:new)
    singleton.define_method(:new) { |**_options| solver }
    RubyVow::Verification::Termination.new(method, "source-digest").run.fetch(0)
  ensure
    singleton.define_method(:new, original_new) if singleton && original_new
  end

  def report_for(status)
    obligation = { "id" => "T51.target:ensures:1", "claim" => "requires -> true", "status" => status,
      "scope" => "ir", "backend" => status == "PROVED" ? "lean" : "smt",
      "assurance" => status == "PROVED" ? "kernel_checked" : "solver_valid", "basis" => status == "PROVED" ? "independent_checker" : "relative_to_tcb",
      "source_digest" => "a" * 64, "spec_digest" => "b" * 64, "assumptions" => [] }
    { "status" => status, "obligations" => [obligation], "expected_keys" => [obligation["id"]], "checked_keys" => [obligation["id"]],
      "independent_checker" => true, "complete" => status == "PROVED",
      "replay_result" => status == "PROVED" ? "PROVED" : "UNKNOWN" }
  end

  def with_process_result(out:, err:, success:, timeout:)
    runner = RubyVow::Verification::ProcessRunner
    singleton = runner.singleton_class
    original_run = singleton.instance_method(:run)
    fake_status = Struct.new(:ok) { def success? = ok }.new(success)
    singleton.define_method(:run) { |_argv, input: nil, timeout_seconds: 10| { out: out, err: err, status: fake_status, timeout: timeout } }
    yield
  ensure
    singleton.define_method(:run, original_run)
  end
end
