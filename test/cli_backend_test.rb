# frozen_string_literal: true

require "minitest/autorun"
require "stringio"
require "json"
require "tmpdir"
require "fileutils"
require_relative "../lib/rubyvow/cli"

class RubyVowCliBackendTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def setup
    @z3 = ENV.fetch("RUBYVOW_Z3")
    @lean = ENV.fetch("RUBYVOW_LEAN")
    raise "RUBYVOW_Z3 does not name an existing executable" unless File.file?(@z3)
    raise "RUBYVOW_LEAN does not name an existing executable" unless File.file?(@lean)
    @previous_z3 = ENV["RUBYVOW_Z3"]
    ENV["RUBYVOW_Z3"] = @z3
    @directory = Dir.mktmpdir("rubyvow-cli-backend-")
    @source = File.join(@directory, "backend.rbv")
    File.write(@source, <<~RBV)
      # rubyvow: 1
      class BackendTarget
        verified def self.identity(x: Integer) -> Integer
          ensures result == x
          x
        end
      end
    RBV
  end

  def teardown
    FileUtils.remove_entry(@directory) if @directory && File.directory?(@directory)
    @previous_z3 ? ENV["RUBYVOW_Z3"] = @previous_z3 : ENV.delete("RUBYVOW_Z3")
    if defined?(@previous_lean)
      @previous_lean ? ENV["RUBYVOW_LEAN"] = @previous_lean : ENV.delete("RUBYVOW_LEAN")
    end
  end

  def test_unknown_backend_is_an_input_error
    code, result = invoke("verify", @source, "--backend", "invalid")

    assert_equal 2, code
    assert_equal "VERIFY_BACKEND_INVALID", result.dig("errors", 0, "code")
  end

  def test_smt_backend_uses_only_the_solver_and_keeps_coverage_validation
    @previous_lean = ENV["RUBYVOW_LEAN"]
    ENV["RUBYVOW_LEAN"] = File.join(@directory, "missing-lean.exe")
    lean = RubyVow::Verification::Lean
    original = lean.instance_method(:check)
    lean.define_method(:check) { |_source, **_options| raise "SMT route invoked Lean" }
    begin
      code, result = invoke("verify", @source, "--backend", "smt")
      File.write(@source, <<~RBV)
        # rubyvow: 1
        class BackendTarget
          verified def self.reject(value: Integer) -> Integer
            fails ArgumentError
            ensures_on ArgumentError, value == old(value)
            raise ArgumentError
          end
        end
      RBV
      exception_code, exception_report = invoke("verify", @source, "--backend", "smt")
    ensure
      lean.define_method(:check, original)
    end

    assert_equal 3, code
    assert_equal "SMT_VALID", result.fetch("status")
    assert_equal "smt", result.fetch("backend_requested")
    assert result.fetch("obligations").all? { |item| item.fetch("backend") == "smt" && item.dig("evidence", "lean_source").nil? }
    refute result.fetch("tcb").include?("Lean kernel")
    refute result.fetch("obligations").any? { |item| item.fetch("trusted_components").include?("Lean kernel") }
    assert_equal 3, exception_code
    exception = exception_report.fetch("obligations").find { |item| item.fetch("id").include?("ensures_on") }
    refute_nil exception
    assert_equal "SMT_VALID", exception.fetch("status")
    assert_equal "solver_validated", exception.fetch("assurance")
    assert_nil exception.dig("evidence", "lean_source")
  end

  def test_lean_backend_emits_kernel_checked_proof_with_real_lean
    @previous_lean = ENV["RUBYVOW_LEAN"]
    ENV["RUBYVOW_LEAN"] = @lean

    code, result = invoke("prove", @source, "--backend", "lean")

    assert_equal 3, code
    assert_equal "CONDITIONAL", result.fetch("status")
    assert_equal "lean", result.fetch("backend_requested")
    refute_empty result.fetch("obligations")
    assert(result.fetch("obligations").all? { |item|
      item.fetch("status") == "PROVED" && item.fetch("backend") == "lean" && item.fetch("assurance") == "kernel_checked"
    })
    assert_equal true, result.fetch("independent_checker")
    assert_equal false, result.fetch("complete")
    assert_equal "UNKNOWN", result.fetch("replay_result")
  end

  def test_explicit_missing_lean_does_not_fall_back_to_smt
    @previous_lean = ENV["RUBYVOW_LEAN"]
    ENV["RUBYVOW_LEAN"] = File.join(@directory, "missing-lean.exe")

    code, result = invoke("verify", @source, "--backend", "lean")

    assert_equal 3, code
    refute_equal "SMT_VALID", result.fetch("status")
    refute result.fetch("obligations").any? { |item| item["status"] == "SMT_VALID" }
    assert_includes result.dig("obligations", 0, "reason_codes"), "LEAN_BACKEND_UNAVAILABLE"
  end

  def test_hybrid_evidence_cannot_drop_its_lean_artifact
    path = File.join(ROOT, "test", "withdraw.rbv")
    report = JSON.parse(JSON.generate(RubyVow::Core.check(path)))
    refute_empty report.fetch("obligations")
    report.fetch("obligations").each { |item| item.fetch("evidence").delete("lean_source") }

    checked = RubyVow::EvidenceChecker.verify(path, report)

    refute checked.fetch(:valid)
    assert checked.fetch(:errors).any? { |error| error.start_with?("PROOF_ARTIFACT_MISSING_OR_TAMPERED:") }
  end

  private

  def invoke(*argv)
    output = StringIO.new
    original_stdout = $stdout
    $stdout = output
    code = RubyVow::CLI.run([*argv, "--format", "json"])
    [code, JSON.parse(output.string)]
  ensure
    $stdout = original_stdout
  end
end
