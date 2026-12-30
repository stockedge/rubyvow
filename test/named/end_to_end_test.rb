# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require "open3"
require "rbconfig"
require_relative "../support/installed_rubyvow"

class EndToEndInstalledGemTest < Minitest::Test
  include InstalledRubyVow

  def test_final_scenario_candidates_run_from_installed_gem_and_never_promote_release_claims
    with_installed_rubyvow do |invoke, gem_root|
      Dir.mktmpdir("rubyvow-final-e2e") do |root|
        # A: the fixture producer's eight-case policy table is fixed, while
        # synthesis only sees a subset and cannot auto-approve its proposal.
        fixture_path = File.expand_path("../fixtures/document_policy_conformance.json", __dir__)
        policy_fixture = JSON.parse(File.read(fixture_path))
        truth_table = policy_fixture.fetch("truth_table")
        assert_equal 8, truth_table.length
        assert_equal 8, truth_table.map { |row| row.values_at("same_tenant", "admin", "owner") }.uniq.length
        truth_table.each do |row|
          expected = row.fetch("same_tenant") && (row.fetch("admin") || row.fetch("owner"))
          assert_equal expected, row.fetch("allowed")
        end
        synthesis = write_json(root, "permission-observations.json", {
          "examples" => [
            { "input" => { "tenant_match" => true, "admin" => false }, "expected" => true },
            { "input" => { "tenant_match" => true, "admin" => true }, "expected" => true }
          ], "max_candidates" => 200
        })
        output, error, process = invoke.call("synthesize", synthesis, "--format", "json")
        assert_includes [0, 3], process.exitstatus, error
        proposal = JSON.parse(output)
        assert_includes %w[UNIQUE_CANDIDATE AMBIGUOUS], proposal.fetch("status")
        refute proposal.fetch("approved")

        # B: a finite order-state search records its bound and cannot become a proof.
        order_model = write_json(root, "order-model.json", {
          "property" => "state >= 0", "generators" => { "state" => { "type" => "integer", "min" => 0, "max" => 3 } }
        })
        output, error, process = invoke.call("model-check", order_model, "--format", "json")
        assert_equal 3, process.exitstatus, error
        bounded = JSON.parse(output)
        assert_equal "BOUNDED", bounded.fetch("status")
        assert_equal 4, bounded.fetch("explored")
        refute bounded.fetch("complete")

        # C: the executable and library come from the installed gem tree.
        source = File.join(root, "ordinary.rb")
        File.write(source, "class Ordinary; def self.call; :ok; end; end\n")
        baseline = Open3.capture3(RbConfig.ruby, "-e", "load ARGV.fetch(0); puts Ordinary.call", source)
        assert baseline[2].success?, baseline[1]
        installed_probe = Open3.capture3(RbConfig.ruby, "-I", File.join(gem_root, "lib"), "-e",
          "require 'rubyvow'; load ARGV.fetch(0); puts [RubyVow::Core.respond_to?(:check), Ordinary.call].join(':')", source)
        assert installed_probe[2].success?, installed_probe[1]
        assert_equal "true:ok", installed_probe[0].strip
        assert_equal "ok", baseline[0].strip
        output, error, process = invoke.call("check", source, "--format", "json")
        assert_includes [1, 2, 3, 4], process.exitstatus, error
        check = JSON.parse(output)
        assert_equal "check", check.fetch("command")
        refute_equal "PROVED", check.fetch("status")

        # D: candidate claims without protected, independently trusted evidence
        # must not create a publication directory.
        evidence = write_json(root, "claimed-proof.json", {
          "schema" => 3, "target" => ["Ordinary.call"], "status" => "UNKNOWN",
          "complete" => false, "independent_checker" => false, "obligations" => []
        })
        manifest = write_json(root, "release-manifest.json", {
          "schema" => 1, "targets" => ["Ordinary.call"], "expected_keys" => [],
          "source_manifest" => [], "artifact_kind" => "release_source"
        })
        destination = File.join(root, "release-candidate")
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
