# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require "stringio"
require_relative "../lib/rubyvow/cli"

class CLIInferTest < Minitest::Test
  def invoke(*args)
    output = StringIO.new
    previous = $stdout
    $stdout = output
    code = RubyVow::CLI.run(["infer", *args, "--format", "json"])
    [code, JSON.parse(output.string)]
  ensure
    $stdout = previous
  end

  def setup_case(dir)
    source = File.join(dir, "policy.rb")
    observations = File.join(dir, "observations.json")
    File.write(source, "class Policy; def self.allowed?(admin); admin; end; end\n")
    [source, observations]
  end

  def test_infer_returns_unapproved_candidates_from_finite_observations
    Dir.mktmpdir do |dir|
      source, observations = setup_case(dir)
      File.write(observations, JSON.generate("examples" => [
        { "input" => { "admin" => true }, "expected" => true }
      ]))
      code, report = invoke(source, "--target", "Policy.allowed?", "--observations", observations)
      assert_equal 0, code
      assert_equal "infer", report.fetch("command")
      assert_equal "Policy.allowed?", report.fetch("target")
      refute report.fetch("approved")
      assert_equal false, report.fetch("normative_approved")
      assert_equal "finite_observations", report.fetch("evidence_kind")
      refute_empty report.fetch("suggested_contracts")
    end
  end

  def test_exception_observation_is_a_failure_and_never_becomes_false
    Dir.mktmpdir do |dir|
      source, observations = setup_case(dir)
      File.write(observations, JSON.generate("examples" => [
        { "input" => { "admin" => false }, "exception" => "RuntimeError" }
      ]))
      code, report = invoke(source, "--target", "Policy.allowed?", "--observations", observations)
      assert_equal 1, code
      assert_equal "OBSERVATION_FAILURE", report.fetch("status")
      assert_equal "exception", report.dig("failed_observation", "kind")
    end
  end

  def test_malformed_and_conflicting_observations_are_rejected
    Dir.mktmpdir do |dir|
      source, observations = setup_case(dir)
      File.write(observations, "not json")
      code, report = invoke(source, "--target", "Policy.allowed?", "--observations", observations)
      assert_equal 2, code
      assert_equal "INFER_INPUT_INVALID", report.dig("errors", 0, "code")

      File.write(observations, JSON.generate("examples" => [
        { "input" => { "admin" => true }, "expected" => true },
        { "input" => { "admin" => true }, "expected" => false }
      ]))
      code, report = invoke(source, "--target", "Policy.allowed?", "--observations", observations)
      assert_equal 1, code
      assert_equal "CONTRADICTORY_SPEC", report.fetch("status")
      refute report.fetch("approved")
    end
  end

  def test_target_must_resolve_once_in_prism_inventory
    Dir.mktmpdir do |dir|
      source, observations = setup_case(dir)
      File.write(observations, JSON.generate("examples" => [
        { "input" => { "admin" => true }, "expected" => true }
      ]))

      code, report = invoke(source, "--target", "Policy.missing?", "--observations", observations)
      assert_equal 2, code
      assert_match(/was not found/, report.dig("errors", 0, "message"))

      File.write(source, "class Policy; def self.allowed?(admin); admin; end; def self.allowed?(admin); admin; end; end\n")
      code, report = invoke(source, "--target", "Policy.allowed?", "--observations", observations)
      assert_equal 2, code
      assert_match(/duplicate definitions/, report.dig("errors", 0, "message"))
    end
  end

  def test_observation_inputs_must_match_prism_parameters_exactly
    Dir.mktmpdir do |dir|
      source, observations = setup_case(dir)
      File.write(observations, JSON.generate("examples" => [
        { "input" => { "admin" => true, "unexpected" => false }, "expected" => true }
      ]))
      code, report = invoke(source, "--target", "Policy.allowed?", "--observations", observations)
      assert_equal 2, code
      assert_match(/exactly the target's parameters/, report.dig("errors", 0, "message"))

      File.write(observations, JSON.generate("examples" => [
        { "input" => { "other" => true }, "expected" => true }
      ]))
      code, report = invoke(source, "--target", "Policy.allowed?", "--observations", observations)
      assert_equal 2, code
      assert_match(/exactly the target's parameters/, report.dig("errors", 0, "message"))

      File.write(observations, JSON.generate("examples" => [
        { "input" => { "admin" => "yes" }, "expected" => true }
      ]))
      code, report = invoke(source, "--target", "Policy.allowed?", "--observations", observations)
      assert_equal 2, code
      assert_match(/must be Integer or Bool/, report.dig("errors", 0, "message"))
    end
  end
end
