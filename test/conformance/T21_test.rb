# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "digest"
require "stringio"
require "rubygems/package"
require_relative "../../lib/rubyvow"

class T21TrustedContractClosureTest < Minitest::Test
  SOURCE = <<~RUBY
    class ReportJob
      def perform
        persist
      end

      private

      def persist
        Ledger.write
      end
    end
  RUBY
  EFFECTS = { "needs" => [], "reads" => [], "writes" => ["ledger"], "fails" => [] }.freeze

  def contracts(revoked: false, approved: true)
    artifact_sha256 = Digest::SHA256.hexdigest("ledger-gem-artifact-v1")
    package = { "name" => "ledger-api", "version" => "2.0.0", "platform" => "ruby",
                "artifact_path" => "ledger-api.gem", "artifact_sha256" => artifact_sha256 }
    history = lambda do |id, is_revoked|
      events = [{ "event_id" => "#{id}:approval-1", "decision" => "approved", "approver" => "security-team",
                  "timestamp" => "2026-12-30T00:00:00Z", "artifact_sha256" => artifact_sha256 }]
      events << { "event_id" => "#{id}:revocation-1", "decision" => "revoked", "approver" => "security-team",
                  "timestamp" => "2026-12-31T00:00:00Z", "artifact_sha256" => artifact_sha256 } if is_revoked
      events
    end
    {
      "Ledger.write" => {
        "id" => "ledger-write-v1", "effects" => EFFECTS,
        "dependencies" => ["ledger-api-v2"], "approved" => approved, "revoked" => false,
        "package" => package, "approval_history" => history.call("ledger-write-v1", false)
      },
      "ledger-api-v2" => {
        "id" => "ledger-api-v2", "effects" => { "needs" => [], "reads" => [], "writes" => [], "fails" => [] },
        "dependencies" => ["crypto-api-v1"], "approved" => true, "revoked" => revoked,
        "package" => package, "approval_history" => history.call("ledger-api-v2", revoked)
      },
      "crypto-api-v1" => {
        "id" => "crypto-api-v1", "effects" => { "needs" => [], "reads" => [], "writes" => [], "fails" => [] },
        "dependencies" => [], "approved" => true, "revoked" => false,
        "package" => package, "approval_history" => history.call("crypto-api-v1", false)
      }
    }
  end

  def analyze(external)
    RubyVow::Analysis::SourceEffects.analyze(
      SOURCE, target: "ReportJob#perform", declared_effects: EFFECTS, external_effects: external
    )
  end

  def test_transitive_assumptions_are_in_evidence_for_indirect_call
    result = analyze(contracts)
    assert_equal "CONDITIONAL", result.fetch("status")
    assert_equal false, result.fetch("complete")
    assert_equal "versioned external package pins and caller-supplied approval-history assertions", result.fetch("conditional_basis")
    assert_equal %w[crypto-api-v1 ledger-api-v2 ledger-write-v1], result.fetch("assumptions")
    assert_equal %w[crypto-api-v1 ledger-api-v2 ledger-write-v1], result.fetch("assumption_closure").map { |item| item.fetch("id") }
    assert_equal ["ledger-api-v2"], result.fetch("assumption_closure").find { |item| item["id"] == "ledger-write-v1" }.fetch("dependency_ids")
    call = result.fetch("resolved_calls").find { |item| item["kind"] == "external_contract" }
    assert_equal "ledger-write-v1", call.fetch("contract_id")
    assert_equal ["ReportJob#perform", "ReportJob#persist", "Ledger.write"], call.fetch("chain")
  end

  def test_revoked_transitive_dependency_blocks_success
    result = analyze(contracts(revoked: true))
    assert_equal "UNKNOWN", result.fetch("status")
    assert_equal [], result.fetch("assumption_closure")
    assert_includes result.fetch("reason_codes"), "UNRESOLVED_DISPATCH"
    assert_match(/revoked/, result.fetch("contract_errors").first.fetch("reason"))
  end

  def test_unapproved_root_missing_dependency_and_cycle_block_success
    unapproved = analyze(contracts(approved: false))
    assert_equal "UNKNOWN", unapproved.fetch("status")
    assert_match(/not approved/, unapproved.fetch("contract_errors").first.fetch("reason"))

    missing = contracts
    missing["ledger-api-v2"]["dependencies"] = ["not-installed"]
    missing_result = analyze(missing)
    assert_equal "UNKNOWN", missing_result.fetch("status")
    assert_match(/missing transitive/, missing_result.fetch("contract_errors").first.fetch("reason"))

    cyclic = contracts
    cyclic["crypto-api-v1"]["dependencies"] = ["ledger-write-v1"]
    cyclic_result = analyze(cyclic)
    assert_equal "UNKNOWN", cyclic_result.fetch("status")
    assert_match(/cycle/, cyclic_result.fetch("contract_errors").first.fetch("reason"))
  end

  def test_missing_or_malformed_pin_and_approval_history_block_conditional_summary
    missing_pin = contracts
    missing_pin["Ledger.write"].delete("package")
    missing_pin_result = analyze(missing_pin)
    assert_equal "UNKNOWN", missing_pin_result.fetch("status")
    assert_match(/package pin/, missing_pin_result.fetch("contract_errors").first.fetch("reason"))

    bad_history = contracts
    bad_history["Ledger.write"]["approval_history"].last["artifact_sha256"] = "f" * 64
    bad_history_result = analyze(bad_history)
    assert_equal "UNKNOWN", bad_history_result.fetch("status")
    assert_match(/approval history/, bad_history_result.fetch("contract_errors").first.fetch("reason"))
  end

  def test_approval_or_dependency_changes_alter_assumption_digest
    original = analyze(contracts).fetch("assumption_closure").to_h { |item| [item.fetch("id"), item.fetch("digest")] }
    changed = contracts
    changed["crypto-api-v1"]["effects"]["needs"] = ["Crypto"]
    revised = analyze(changed).fetch("assumption_closure").to_h { |item| [item.fetch("id"), item.fetch("digest")] }
    refute_equal original.fetch("crypto-api-v1"), revised.fetch("crypto-api-v1")

    pinned_change = contracts
    pinned_change["crypto-api-v1"]["package"]["version"] = "3.0.0"
    pin_revised = analyze(pinned_change).fetch("assumption_closure").to_h { |item| [item.fetch("id"), item.fetch("digest")] }
    refute_equal original.fetch("crypto-api-v1"), pin_revised.fetch("crypto-api-v1")
  end

  def test_fully_internal_effect_summary_remains_tested
    source = <<~RUBY
      class LocalJob
        def perform
          helper
        end

        private

        def helper
          nil
        end
      end
    RUBY
    empty = { "needs" => [], "reads" => [], "writes" => [], "fails" => [] }
    result = RubyVow::Analysis::SourceEffects.analyze(
      source, target: "LocalJob#perform", declared_effects: empty, external_effects: {}
    )
    assert_equal "TESTED", result.fetch("status")
    assert_empty result.fetch("assumption_closure")
    assert_empty result.fetch("assumptions")
  end

  def test_cli_produces_conditional_effect_report_from_approved_dependency_closure
    Dir.mktmpdir("rubyvow-t21-cli") do |dir|
      source_path = File.join(dir, "job.rb")
      manifest_path = File.join(dir, "effects.json")
      File.write(source_path, SOURCE)
      artifact_path = File.join(dir, "ledger-api.gem")
      spec = Gem::Specification.new do |gem|
        gem.name = "ledger-api"
        gem.version = "2.0.0"
        gem.summary = "T21 pinned external fixture"
        gem.authors = ["RubyVow T21"]
        gem.files = []
        gem.license = "MIT"
      end
      Gem::Package.build(spec, true, false, artifact_path)
      artifact_digest = Digest::SHA256.file(artifact_path).hexdigest
      pinned = contracts
      pinned.each_value do |record|
        record.fetch("package")["artifact_sha256"] = artifact_digest
        record.fetch("package")["artifact_path"] = File.basename(artifact_path)
        record.fetch("approval_history").each { |event| event["artifact_sha256"] = artifact_digest }
      end
      manifest = { "target" => "ReportJob#perform", "declared_effects" => EFFECTS,
        "external_effects" => pinned }
      File.write(manifest_path, JSON.generate(manifest))
      previous = $stdout
      output = StringIO.new
      $stdout = output
      code = RubyVow::CLI.run(["effects", source_path, "--manifest", manifest_path, "--format", "json"])
      report = JSON.parse(output.string)
      assert_equal 3, code
      assert_equal "CONDITIONAL", report.fetch("status")
      assert_equal false, report.fetch("complete")
      assert_equal %w[crypto-api-v1 ledger-api-v2 ledger-write-v1], report.fetch("assumptions")
      assert_equal "effects", report.fetch("command")

      pinned["Ledger.write"]["package"]["artifact_sha256"] = "f" * 64
      File.write(manifest_path, JSON.generate(manifest))
      output = StringIO.new
      $stdout = output
      invalid_code = RubyVow::CLI.run(["effects", source_path, "--manifest", manifest_path, "--format", "json"])
      invalid = JSON.parse(output.string)
      assert_equal 2, invalid_code
      assert_equal "ERROR", invalid.fetch("status")
      assert_match(/artifact digest mismatch/, invalid.dig("errors", 0, "message"))

      pinned = contracts
      pinned.each_value do |record|
        record.fetch("package")["artifact_sha256"] = artifact_digest
        record.fetch("package")["artifact_path"] = File.basename(artifact_path)
        record.fetch("approval_history").each { |event| event["artifact_sha256"] = artifact_digest }
      end
      pinned["Ledger.write"]["package"]["version"] = "9.9.9"
      manifest["external_effects"] = pinned
      File.write(manifest_path, JSON.generate(manifest))
      output = StringIO.new
      $stdout = output
      mismatch_code = RubyVow::CLI.run(["effects", source_path, "--manifest", manifest_path, "--format", "json"])
      mismatch = JSON.parse(output.string)
      assert_equal 2, mismatch_code
      assert_match(/artifact identity mismatch/, mismatch.dig("errors", 0, "message"))

      File.write(artifact_path, "not a gem package")
      invalid_artifact_digest = Digest::SHA256.file(artifact_path).hexdigest
      malformed_pin = contracts
      malformed_pin.each_value do |record|
        record.fetch("package")["artifact_sha256"] = invalid_artifact_digest
        record.fetch("package")["artifact_path"] = File.basename(artifact_path)
        record.fetch("approval_history").each { |event| event["artifact_sha256"] = invalid_artifact_digest }
      end
      manifest["external_effects"] = malformed_pin
      File.write(manifest_path, JSON.generate(manifest))
      output = StringIO.new
      $stdout = output
      malformed_code = RubyVow::CLI.run(["effects", source_path, "--manifest", manifest_path, "--format", "json"])
      malformed = JSON.parse(output.string)
      assert_equal 2, malformed_code
      assert_match(/not a valid gem/, malformed.dig("errors", 0, "message"))
    ensure
      $stdout = previous
    end
  end

  def test_pinned_external_contract_does_not_resolve_dynamic_dispatch
    dynamic_source = <<~RUBY
      class DynamicReportJob
        def perform
          send(:persist)
        end
      end
    RUBY
    result = RubyVow::Analysis::SourceEffects.analyze(
      dynamic_source, target: "DynamicReportJob#perform", declared_effects: EFFECTS,
      external_effects: contracts
    )
    assert_equal "UNKNOWN", result.fetch("status")
    assert_empty result.fetch("assumption_closure")
    assert_equal "dynamic dispatch", result.dig("unresolved_calls", 0, "reason")
  end
end
