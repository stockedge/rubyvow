# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "digest"
require "stringio"
require "tmpdir"
require_relative "../lib/rubyvow/cli"

class CLIContractSynthesisTest < Minitest::Test
  def invoke(*args)
    output = StringIO.new
    previous = $stdout
    $stdout = output
    code = RubyVow::CLI.run([*args, "--format", "json"])
    [code, JSON.parse(output.string)]
  ensure
    $stdout = previous
  end

  def test_synthesize_accepts_a_source_path_and_keeps_result_non_promoting
    Dir.mktmpdir do |dir|
      source = File.join(dir, "sample.rbv")
      original = File.read(File.expand_path("../examples/verified_withdraw.rbv", __dir__)).sub(/^    balance - amount$/, "    implement")
      File.write(source, original)
      code, report = invoke("synthesize", source, "--target", "AccountMath.withdraw")
      assert_equal 3, code
      assert_equal "synthesize", report.fetch("command")
      assert_includes %w[UNIQUE_CANDIDATE AMBIGUOUS], report.fetch("status")
      assert_includes report.fetch("candidates"), "(balance - amount)"
      assert_equal false, report.fetch("approved")
      assert_equal "NOT_PROVED", report.fetch("proof_status")
      refute report.key?("approval")
      assert_equal original, File.read(source)
    end
  end

  def test_verify_repair_replays_raw_counterexample_array_and_never_changes_source
    Dir.mktmpdir do |dir|
      source = File.join(dir, "sample.rbv")
      original = File.read(File.expand_path("../examples/verified_withdraw.rbv", __dir__)).sub(/^    balance - amount$/, "    balance + amount")
      File.write(source, original)
      counterexamples = File.join(dir, "counterexamples.json")
      pins = File.join(dir, "pins.json")
      File.write(counterexamples, JSON.generate([{ "balance" => 100, "amount" => 30 }]))
      File.write(pins, JSON.generate("source" => { "path" => source, "sha256" => Digest::SHA256.file(source).hexdigest }))
      code, report = invoke("verify", "--repair", source, "--target", "AccountMath.withdraw", "--counterexamples", counterexamples, "--pins", pins)
      assert_equal "verify --repair", report.fetch("command")
      assert_equal 3, code
      assert_equal "PROPOSED_REPAIR", report.fetch("status")
      assert_equal "(balance - amount)", report.fetch("candidate_expression")
      assert_equal false, report.fetch("approved")
      assert_equal true, report.dig("evidence", "source_unchanged")
      assert_equal original, File.read(source)
    end
  end

  def test_contract_mode_rejects_missing_and_conflicting_arguments
    Dir.mktmpdir do |dir|
      source = File.join(dir, "sample.rbv")
      File.write(source, "# rubyvow: 1\nclass Sample; end\n")
      code, report = invoke("verify", "--repair", source, "--target", "Sample.call")
      assert_equal 2, code
      assert_equal "ERROR", report.fetch("status")
      code, report = invoke("synthesize", source, "--target", "Sample.call", "--repair")
      assert_equal 2, code
      assert_equal "ERROR", report.fetch("status")
      code, report = invoke("verify", "--target", "Sample.call", source)
      assert_equal 2, code
      assert_equal "ERROR", report.fetch("status")
      pins = File.join(dir, "pins.json")
      File.write(pins, "{}")
      code, report = invoke("synthesize", source, "--target", "Sample.call", "--pins", pins)
      assert_equal 2, code
      assert_equal "ERROR", report.fetch("status")
    end
  end
end
