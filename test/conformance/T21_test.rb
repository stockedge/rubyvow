# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "stringio"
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
    {
      "Ledger.write" => {
        "id" => "ledger-write-v1", "effects" => EFFECTS,
        "dependencies" => ["ledger-api-v2"], "approved" => approved, "revoked" => false
      },
      "ledger-api-v2" => {
        "id" => "ledger-api-v2", "effects" => { "needs" => [], "reads" => [], "writes" => [], "fails" => [] },
        "dependencies" => ["crypto-api-v1"], "approved" => true, "revoked" => revoked
      },
      "crypto-api-v1" => {
        "id" => "crypto-api-v1", "effects" => { "needs" => [], "reads" => [], "writes" => [], "fails" => [] },
        "dependencies" => [], "approved" => true, "revoked" => false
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
    assert_equal "approved transitive external effect-contract closure", result.fetch("conditional_basis")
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

  def test_approval_or_dependency_changes_alter_assumption_digest
    original = analyze(contracts).fetch("assumption_closure").to_h { |item| [item.fetch("id"), item.fetch("digest")] }
    changed = contracts
    changed["crypto-api-v1"]["effects"]["needs"] = ["Crypto"]
    revised = analyze(changed).fetch("assumption_closure").to_h { |item| [item.fetch("id"), item.fetch("digest")] }
    refute_equal original.fetch("crypto-api-v1"), revised.fetch("crypto-api-v1")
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
      manifest = { "target" => "ReportJob#perform", "declared_effects" => EFFECTS,
        "external_effects" => contracts }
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
    ensure
      $stdout = previous
    end
  end
end
