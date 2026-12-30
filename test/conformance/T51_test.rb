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
      output = StringIO.new
      $stdout = output
      code = RubyVow::CLI.run(["check", path, "--format", "json"])
      payload = JSON.parse(output.string)
      assert_equal 3, code
      assert_equal "CONDITIONAL", payload.fetch("status")
    ensure
      $stdout = prior_stdout if prior_stdout
      core_singleton.define_method(:check, original_check) if core_singleton && original_check
    end
  end

  def test_fake_unsat_conflicting_with_replayed_counterexample_is_isolated
    Dir.mktmpdir("rubyvow-t51") do |dir|
      path = File.join(dir, "mutant.rbv")
      File.write(path, <<~RBV)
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
      output = StringIO.new
      $stdout = output
      code = RubyVow::CLI.run(["check", path, "--format", "json"])
      payload = JSON.parse(output.string)
      assert_equal 4, code
      assert_equal "ERROR", payload.fetch("status")
      assert_equal "QUARANTINED", payload.dig("quarantine", "status")
      assert_equal [obligation[:id]], payload.dig("quarantine", "obligation_ids")
    ensure
      $stdout = prior_stdout if prior_stdout
      core_singleton.define_method(:check, original_check) if core_singleton && original_check
    end
  end

  def test_empty_successful_solver_output_is_unknown
    with_process_result(out: "", err: "", success: true, timeout: false) do
      result = RubyVow::Verification::Z3.new.check_unsat("(set-logic ALL)")
      assert_equal :unknown, result[:status]
      assert_equal 3, RubyVow::CLI.adjudicate(report_for("UNKNOWN"))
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

  private

  def report_for(status)
    obligation = { "id" => "T51.target:ensures:1", "claim" => "requires -> true", "status" => status,
      "scope" => "ir", "backend" => status == "PROVED" ? "lean" : "smt",
      "assurance" => status == "PROVED" ? "kernel_checked" : "solver_valid", "basis" => status == "PROVED" ? "independent_checker" : "relative_to_tcb",
      "source_digest" => "a" * 64, "spec_digest" => "b" * 64, "assumptions" => [] }
    { "status" => status, "obligations" => [obligation], "expected_keys" => [obligation["id"]], "checked_keys" => [obligation["id"]],
      "independent_checker" => true, "complete" => true }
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
