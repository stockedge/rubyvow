# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "digest"
require "tmpdir"
require "fileutils"
require "open3"
require "rbconfig"
require_relative "../lib/rubyvow/ledger"

class PlanValidationTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  PLAN_STATES = %w[TODO ACTIVE VERIFYING REVIEW DONE BLOCKED STALE].freeze

  def setup
    @plan = JSON.parse(File.read(File.join(ROOT, "work", "plan.json")))
    @items = JSON.parse(JSON.generate(@plan.fetch("items")))
  end

  def test_repository_plan_is_spec_mapped_and_ledger_state_is_synchronized
    result = RubyVow::Ledger.validate_repository(root: ROOT)
    assert_equal "VALID", result.fetch("status")
    assert_equal 97, result.fetch("items")
    assert_match(/\A[0-9a-f]{64}\z/, result.fetch("plan_digest"))
    assert_match(/\A[0-9a-f]{64}\z/, result.fetch("traceability_digest"))
    assert_match(/\A[0-9a-f]{64}\z/, result.fetch("ledger_digest"))
    plan_counts = counts_from_states(@items.to_h { |item| [item.fetch("id"), item.fetch("state")] })
    ledger_counts = counts_from_ledger
    assert_equal plan_counts, ledger_counts, "plan and ledger independently describe the same state inventory"
    assert_equal ledger_counts, result.fetch("state_counts")
    first = @items.find { |item| item.fetch("id") == "V00" }
    assert_equal "VERIFYING", first.fetch("state")
    assert_nil RubyVow::Ledger.choose(@items), "downstream TODO items stay blocked until V00 is DONE"
    assert_equal ["AGENT-V00"], first.fetch("requirement_ids")
    assert_includes first.fetch("acceptance_criteria"), "CRuby"
    assert_equal "bin/bootstrap --profile full --format json", first.fetch("command")
  end

  def test_plan_check_entrypoint_validates_repository_and_candidate_root
    script = File.join(ROOT, "bin", "plan-check")
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, script, "--root", ROOT, "--format", "json")
    assert status.success?, stderr
    result = JSON.parse(stdout)
    assert_equal "VALID", result.fetch("status")
    assert_equal 97, result.fetch("items")

    Dir.mktmpdir("rubyvow-plan-check-cli") do |root|
      FileUtils.mkdir_p(File.join(root, "work"))
      File.write(File.join(root, "work", "plan.json"), "{}\n")
      File.write(File.join(root, "WORK_LEDGER.md"), "Plan target: full-spec\n")
      bad_out, _bad_err, bad_status = Open3.capture3(RbConfig.ruby, script, "--root", root, "--format", "json")
      assert_equal 2, bad_status.exitstatus
      assert_equal "ERROR", JSON.parse(bad_out).fetch("status")
    end
  end

  def test_exact_id_inventory_rejects_missing_extra_and_duplicate_rows
    missing = duplicate_items
    missing.reject! { |item| item.fetch("id") == "T54" }
    assert_raises(RuntimeError) { RubyVow::Ledger.validate!(missing) }

    extra = duplicate_items
    extra.last["id"] = "X01"
    assert_raises(RuntimeError) { RubyVow::Ledger.validate!(extra) }

    duplicate = duplicate_items
    duplicate.last["id"] = duplicate.first.fetch("id")
    assert_raises(RuntimeError) { RubyVow::Ledger.validate!(duplicate) }
  end

  def test_unknown_dependencies_duplicate_dependencies_and_cycles_are_rejected
    unknown = duplicate_items
    unknown.find { |item| item.fetch("id") == "V01" }["depends_on"] = ["MISSING"]
    assert_raises(RuntimeError) { RubyVow::Ledger.validate!(unknown) }

    repeated = duplicate_items
    repeated.find { |item| item.fetch("id") == "V01" }["depends_on"] = %w[V00 V00]
    assert_raises(RuntimeError) { RubyVow::Ledger.validate!(repeated) }

    cycle = duplicate_items
    cycle.find { |item| item.fetch("id") == "V00" }["depends_on"] = ["V01"]
    assert_raises(RuntimeError) { RubyVow::Ledger.validate!(cycle) }
  end

  def test_done_requires_matching_nonempty_digest_checked_evidence
    items = duplicate_items
    item = items.find { |entry| entry.fetch("id") == "V00" }
    item["state"] = "DONE"
    error = assert_raises(RuntimeError) { RubyVow::Ledger.validate!(items) }
    assert_match(/V00 DONE requires explicit passed independent review and approval/, error.message)
    item["evidence"] = nil
    error = assert_raises(RuntimeError) { RubyVow::Ledger.validate!(items) }
    assert_match(/DONE without evidence/, error.message)

    Dir.mktmpdir("rubyvow-plan-evidence") do |root|
      path = File.join(root, "proof.json")
      File.write(path, JSON.generate({ "status" => "REVIEWED_APPROVED", "approved" => true,
        "independent_review" => { "status" => "PASSED" } }) + "\n")
      relative = "proof.json"
      item["evidence"] = { "path" => relative, "sha256" => Digest::SHA256.file(path).hexdigest,
        "command" => "ruby proof-check.rb", "exit_code" => 0, "expected_obligations" => 1,
        "observed_obligations" => 0 }
      error = assert_raises(RuntimeError) { RubyVow::Ledger.validate!(items, root: root) }
      assert_match(/counts do not match/, error.message)
      item["evidence"]["observed_obligations"] = 1
      assert RubyVow::Ledger.validate!(items, root: root)
      item["evidence"]["sha256"] = "0" * 64
      RubyVow::Ledger.validate!(items, root: root)
      assert_equal "STALE", item.fetch("state")

      item["state"] = "DONE"
      item["evidence"]["path"] = "../outside.json"
      error = assert_raises(RuntimeError) { RubyVow::Ledger.validate!(items, root: root) }
      assert_match(/repository-relative/, error.message)

      dependent = duplicate_items
      child = dependent.find { |entry| entry.fetch("id") == "V01" }
      child["state"] = "DONE"
      child["evidence"] = { "path" => "proof.json", "sha256" => Digest::SHA256.file(path).hexdigest,
        "command" => "ruby proof-check.rb", "exit_code" => 0, "expected_obligations" => 1,
        "observed_obligations" => 1 }
      error = assert_raises(RuntimeError) { RubyVow::Ledger.validate!(dependent, root: root) }
      assert_match(/DONE before dependencies/, error.message)
    end
  end

  def test_v01_and_t01_unreviewed_summaries_cannot_be_forged_done
    {
      "V01" => { "approved_ancestors" => %w[V00], "source" => "V01.json" },
      "T01" => { "approved_ancestors" => %w[V00 V01], "source" => "T01.json" }
    }.each do |id, configuration|
      Dir.mktmpdir("rubyvow-unreviewed-#{id.downcase}") do |root|
        items = duplicate_items
        configuration.fetch("approved_ancestors").each do |ancestor_id|
          ancestor = items.find { |entry| entry.fetch("id") == ancestor_id }
          attach_reviewed_done(ancestor, root, "#{ancestor_id}.json")
        end
        item = items.find { |entry| entry.fetch("id") == id }
        source = File.join(ROOT, "work", "evidence", configuration.fetch("source"))
        summary = JSON.parse(File.read(source))
        item["state"] = "DONE"
        attach_summary(item, root, "#{id}.json", summary,
          command_exit: 0, expected: 1, observed: 1)

        error = assert_raises(RuntimeError) { RubyVow::Ledger.validate!(items, root: root) }
        assert_match(/#{id} DONE requires explicit passed independent review and approval/, error.message)
      end
    end
  end

  def test_agent_next_reports_no_ready_item_when_v00_is_verifying
    script = File.join(ROOT, "bin", "agent-next")
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, script, "--format", "json")
    assert_equal 3, status.exitstatus, stderr
    result = JSON.parse(stdout)
    assert_nil result.fetch("item")
    assert_equal "full-spec", result.fetch("target")
  end

  def test_work_ledger_mismatch_blocks_candidate_plan
    Dir.mktmpdir("rubyvow-plan-ledger") do |root|
      FileUtils.mkdir_p(File.join(root, "work"))
      FileUtils.cp(File.join(ROOT, "work", "plan.json"), File.join(root, "work", "plan.json"))
      FileUtils.cp(File.join(ROOT, "work", "spec-traceability.json"), File.join(root, "work", "spec-traceability.json"))
      ledger = File.read(File.join(ROOT, "WORK_LEDGER.md"))
      ledger = ledger.sub("| T01 | VERIFYING |", "| T01 | REVIEW |")
      File.write(File.join(root, "WORK_LEDGER.md"), ledger)
      error = assert_raises(RuntimeError) { RubyVow::Ledger.validate_repository(root: root) }
      assert_match(/state snapshot does not match/, error.message)
    end
  end

  def test_candidate_plan_cannot_drop_or_rewrite_spec_traceability
    Dir.mktmpdir("rubyvow-plan-spec-map") do |root|
      FileUtils.mkdir_p(File.join(root, "work"))
      plan = JSON.parse(File.read(File.join(ROOT, "work", "plan.json")))
      map = JSON.parse(File.read(File.join(ROOT, "work", "spec-traceability.json")))
      plan.fetch("items").find { |item| item.fetch("id") == "V00" }["acceptance_criteria"] = "all good"
      File.write(File.join(root, "work", "plan.json"), JSON.pretty_generate(plan))
      File.write(File.join(root, "work", "spec-traceability.json"), JSON.pretty_generate(map))
      File.write(File.join(root, "WORK_LEDGER.md"), File.read(File.join(ROOT, "WORK_LEDGER.md")))
      error = assert_raises(RuntimeError) { RubyVow::Ledger.validate_repository(root: root) }
      assert_match(/differs from spec traceability field acceptance_criteria/, error.message)

      plan.fetch("items").find { |item| item.fetch("id") == "V00" }["acceptance_criteria"] = map.fetch("items").find { |item| item.fetch("id") == "V00" }.fetch("acceptance_criteria")
      File.write(File.join(root, "work", "plan.json"), JSON.pretty_generate(plan))
      map.fetch("items").reject! { |item| item.fetch("id") == "T54" }
      File.write(File.join(root, "work", "spec-traceability.json"), JSON.pretty_generate(map))
      error = assert_raises(RuntimeError) { RubyVow::Ledger.validate_repository(root: root) }
      assert_match(/traceability ID inventory mismatch/, error.message)
    end
  end

  def test_ci_scaffold_is_read_only_uses_base_checker_and_keeps_candidate_as_data
    workflow = File.read(File.join(ROOT, ".github", "workflows", "plan-evidence-check.yml"))
    assert_match(/^  pull_request:/, workflow)
    assert_includes workflow, "github.event.pull_request.base.sha"
    assert_includes workflow, "github.event.pull_request.head.sha"
    assert_includes workflow, "ruby trusted/bin/plan-check --root candidate"
    assert_includes workflow, "persist-credentials: false"
    assert_match(/permissions:\s+contents: read/m, workflow)
    refute_includes workflow, "pull_request_target"
    refute_includes workflow, "workflow_dispatch"
    refute_match(/secrets\./i, workflow)
    refute_includes workflow, "workflow-approval"
  end

  def test_plan_generator_preserves_states_and_synchronizes_ledger_snapshot
    Dir.mktmpdir("rubyvow-plan-generator") do |root|
      work = File.join(root, "work")
      FileUtils.mkdir_p(work)
      FileUtils.cp(File.join(ROOT, "work", "generate-plan.rb"), File.join(work, "generate-plan.rb"))
      FileUtils.cp(File.join(ROOT, "work", "spec-traceability.json"), File.join(work, "spec-traceability.json"))
      FileUtils.cp(File.join(ROOT, "work", "plan.json"), File.join(work, "plan.json"))
      FileUtils.cp(File.join(ROOT, "WORK_LEDGER.md"), File.join(root, "WORK_LEDGER.md"))
      plan_path = File.join(work, "plan.json")
      plan = JSON.parse(File.read(plan_path))
      plan.fetch("items").find { |item| item.fetch("id") == "T01" }["state"] = "ACTIVE"
      File.write(plan_path, JSON.pretty_generate(plan))

      stdout, stderr, status = Open3.capture3(RbConfig.ruby, File.join(work, "generate-plan.rb"), chdir: root)
      assert status.success?, "#{stderr}\n#{stdout}"
      result = RubyVow::Ledger.validate_repository(root: root)
      assert_equal "VALID", result.fetch("status")
      assert_equal "ACTIVE", JSON.parse(File.read(plan_path)).fetch("items").find { |item| item.fetch("id") == "T01" }.fetch("state")
      assert_includes File.read(File.join(root, "WORK_LEDGER.md")), "| T01 | ACTIVE |"
    end
  end

  private

  def duplicate_items
    JSON.parse(JSON.generate(@items))
  end

  def counts_from_states(states_by_id)
    PLAN_STATES.to_h { |state| [state, states_by_id.values.count(state)] }
  end

  def counts_from_ledger
    ledger = File.read(File.join(ROOT, "WORK_LEDGER.md"))
    block = ledger[/<!-- RUBYVOW_PLAN_STATES_BEGIN -->(.*?)<!-- RUBYVOW_PLAN_STATES_END -->/m, 1]
    raise "ledger plan state block missing" unless block
    rows = block.scan(/^\|\s*((?:V|T)\d{2})\s*\|\s*(TODO|ACTIVE|VERIFYING|REVIEW|DONE|BLOCKED|STALE)\s*\|\s*$/)
    plan_ids = @items.map { |item| item.fetch("id") }.sort
    ledger_ids = rows.map(&:first)
    raise "ledger plan state IDs are duplicated" unless ledger_ids.uniq.length == ledger_ids.length
    raise "ledger plan state ID is outside current plan" unless (ledger_ids - plan_ids).empty?
    states_by_id = plan_ids.to_h { |id| [id, "TODO"] }
    rows.each { |id, state| states_by_id[id] = state }
    counts_from_states(states_by_id)
  end

  def attach_reviewed_done(item, root, filename)
    attach_summary(item, root, filename,
      { "status" => "REVIEWED_APPROVED", "approved" => true,
        "independent_review" => { "status" => "PASSED" } },
      command_exit: 0, expected: 1, observed: 1)
    item["state"] = "DONE"
  end

  def attach_summary(item, root, filename, summary, command_exit:, expected:, observed:)
    path = File.join(root, filename)
    File.write(path, JSON.generate(summary) + "\n")
    item["evidence"] = { "path" => filename, "sha256" => Digest::SHA256.file(path).hexdigest,
      "command" => "ruby verification.rb", "exit_code" => command_exit,
      "expected_obligations" => expected, "observed_obligations" => observed }
  end
end
