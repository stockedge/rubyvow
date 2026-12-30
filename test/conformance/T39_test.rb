# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require "fileutils"
require_relative "../support/installed_rubyvow"

class T39InstalledCLITest < Minitest::Test
  include InstalledRubyVow

  def test_pbt_seeded_failure_shrinks_and_counterexample_replays_through_installed_gem
    with_installed_rubyvow do |invoke, _gem_root|
      Dir.mktmpdir("rubyvow-t39-pbt") do |root|
        manifest_path = write_json(root, "property.json", {
          "property" => "x >= 0", "generators" => { "x" => { "type" => "integer", "min" => -40, "max" => 40 } },
          "seed" => 17, "runs" => 200
        })
        stdout, stderr, process = invoke.call("pbt", manifest_path, "--format", "json")
        assert_equal 1, process.exitstatus, stderr
        report = JSON.parse(stdout)
        assert_equal "REFUTED", report.fetch("status")
        assert_equal 17, report.fetch("seed")
        assert_equal 200, report.fetch("search_limit")
        assert_operator report.fetch("generated"), :>, 0
        assert_equal false, report.fetch("complete")
        assert_operator report.dig("counterexample", "x"), :<, 0
        assert_operator report.dig("counterexample", "x").abs, :<, report.dig("original_input", "x").abs
        repeated_out, repeated_error, repeated_process = invoke.call("pbt", manifest_path, "--format", "json")
        assert repeated_process.success? || repeated_process.exitstatus == 1, repeated_error
        repeated = JSON.parse(repeated_out)
        assert_equal report.values_at("seed", "search_limit", "generated", "original_input", "counterexample"),
          repeated.values_at("seed", "search_limit", "generated", "original_input", "counterexample")

        report_path = write_json(root, "counterexample.json", report)
        replay_out, replay_err, replay_process = invoke.call("counterexample", report_path, "--format", "json")
        assert_equal 1, replay_process.exitstatus, replay_err
        replay = JSON.parse(replay_out)
        assert_equal "REFUTED", replay.fetch("status")
        assert replay.fetch("reproduced")
        assert_equal report.fetch("counterexample"), replay.fetch("input")
        tampered = report.merge("property" => "x > 0")
        tampered_path = write_json(root, "tampered-counterexample.json", tampered)
        tampered_out, _tampered_error, tampered_process = invoke.call("counterexample", tampered_path, "--format", "json")
        assert_equal 2, tampered_process.exitstatus
        assert_equal "ERROR", JSON.parse(tampered_out).fetch("status")
      end
    end
  end

  def test_synthesis_and_equivalence_alias_launch_from_installed_gem
    with_installed_rubyvow do |invoke, _gem_root|
      Dir.mktmpdir("rubyvow-t39-cli") do |root|
        synthesis = write_json(root, "synthesis.json", {
          "examples" => [
            { "input" => { "x" => 0 }, "expected" => 1 },
            { "input" => { "x" => 1 }, "expected" => 2 }
          ], "max_candidates" => 1000
        })
        output, error, process = invoke.call("synthesize", synthesis, "--format", "json")
        assert_includes [0, 3], process.exitstatus, error
        proposal = JSON.parse(output)
        assert_includes %w[UNIQUE_CANDIDATE AMBIGUOUS], proposal.fetch("status")
        refute proposal.fetch("approved")
        assert_includes proposal.fetch("candidates"), "(x + 1)"

        left = File.join(root, "left.rb")
        right = File.join(root, "right.rb")
        File.write(left, "class Pair\n  def self.call(x)\n    x + 1\n  end\nend\n")
        File.write(right, "class Pair\n  def self.call(x)\n    1 + x\n  end\nend\n")
        equiv_out, _equiv_error, equiv_process = invoke.call("prove-equivalent", left, right,
          "--left-target", "Pair.call", "--right-target", "Pair.call", "--format", "json")
        result = JSON.parse(equiv_out)
        assert_equal "prove-equivalent", result.fetch("command")
        assert_includes %w[SMT_VALID UNKNOWN REFUTED], result.fetch("status")
        expected_exit = result.fetch("status") == "REFUTED" ? 1 : 3
        assert_equal expected_exit, equiv_process.exitstatus
        if result.fetch("obligations", []).empty?
          assert_equal "UNKNOWN", result.fetch("status")
          assert_includes result.fetch("errors").map { |entry| entry.fetch("code") }, "EQUIVALENCE_UNSUPPORTED"
        else
          assert_equal result.fetch("status"), result.dig("obligations", 0, "status")
        end

        source = File.join(root, "proof-input.rbv")
        File.write(source, <<~RBV)
          class ProofInput
            verified def self.call(x: Integer) -> Integer
              ensures result == x
              x
            end
          end
        RBV
        prove_out, _prove_error, prove_process = invoke.call("prove", source, "--format", "json")
        prove = JSON.parse(prove_out)
        assert_equal "verify", prove.fetch("command")
        assert_includes [0, 1, 3, 4], prove_process.exitstatus
        refute_equal "BOUNDED", prove.fetch("status")
      end
    end
  end

  def test_finite_model_check_is_bounded_and_verify_does_not_consume_it
    with_installed_rubyvow do |invoke, _gem_root|
      Dir.mktmpdir("rubyvow-t39-model") do |root|
        manifest = write_json(root, "model.json", {
          "property" => "x >= 0", "generators" => { "x" => { "type" => "integer", "min" => 0, "max" => 4 } }
        })
        output, _error, process = invoke.call("model-check", manifest, "--format", "json")
        assert_equal 3, process.exitstatus
        bounded = JSON.parse(output)
        assert_equal "BOUNDED", bounded.fetch("status")
        assert_equal 5, bounded.fetch("explored")
        refute bounded.fetch("complete")

        bounded_path = write_json(root, "bounded-report.json", bounded)
        verify_out, _verify_error, verify_process = invoke.call("verify", bounded_path, "--format", "json")
        refute_equal 0, verify_process.exitstatus
        verify_result = JSON.parse(verify_out)
        refute_equal "PROVED", verify_result.fetch("status")
        refute verify_result.fetch("obligations", []).any? { |item| item["status"] == "PROVED" }
      end
    end
  end

  def test_verified_build_rejects_incomplete_evidence_before_staging
    with_installed_rubyvow do |invoke, _gem_root|
      Dir.mktmpdir("rubyvow-t39-build") do |root|
        evidence = write_json(root, "evidence.json", {
          "schema" => 3, "status" => "UNKNOWN", "target" => ["Pair.call"],
          "independent_checker" => false, "complete" => false, "obligations" => []
        })
        manifest = write_json(root, "manifest.json", {
          "schema" => 1, "targets" => ["Pair.call"], "expected_keys" => [],
          "source_manifest" => [], "artifact_kind" => "release_source"
        })
        destination = File.join(root, "staged")
        output, error, process = invoke.call("build", "--verified", "--evidence", evidence,
          "--manifest", manifest, "--output", destination, "--format", "json")
        assert_equal 3, process.exitstatus, error
        assert_equal "UNKNOWN", JSON.parse(output).fetch("status")
        refute File.exist?(destination)
      end
    end
  end

  private

  def write_json(root, name, value)
    path = File.join(root, name)
    File.write(path, JSON.pretty_generate(value))
    path
  end
end
