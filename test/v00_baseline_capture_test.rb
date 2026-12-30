# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fileutils"
require "json"
require "open3"
require_relative "../work/capture-v00-baseline"

class V00BaselineCaptureTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  RUBY34 = "C:/Ruby34-x64/bin/ruby.exe"

  def test_upstream_pin_requires_matching_clean_git_checkout
    Dir.mktmpdir("rubyvow-v00-upstream") do |directory|
      git!(directory, "init")
      git!(directory, "config", "user.name", "V00 fixture")
      git!(directory, "config", "user.email", "v00@example.invalid")
      git!(directory, "remote", "add", "origin", "https://github.com/stockedge/rubylemma.git")
      File.write(File.join(directory, "README.md"), "synthetic provenance fixture\n")
      git!(directory, "add", "README.md")
      git!(directory, "commit", "-m", "local fixture")
      revision = git!(directory, "rev-parse", "HEAD").strip
      lock = JSON.parse(File.read(File.join(ROOT, "upstream.lock.json")))
      lock.fetch("dependencies").fetch("rubylemma")["revision"] = revision

      assert_equal "VERIFIED", RubyVowV00Baseline.verify_upstream(directory, lock).fetch("status")
      File.write(File.join(directory, "README.md"), "changed\n")
      rejected = RubyVowV00Baseline.verify_upstream(directory, lock)
      assert_equal "REJECTED", rejected.fetch("status")
      refute rejected.fetch("clean")
    end
  end

  def test_missing_upstream_is_unverified_and_cannot_complete_v00
    lock = JSON.parse(File.read(File.join(ROOT, "upstream.lock.json")))
    assert_equal "UNVERIFIED", RubyVowV00Baseline.verify_upstream(nil, lock).fetch("status")
    refute RubyVowV00Baseline.capture_complete?({
      "upstream" => { "status" => "UNVERIFIED" },
      "runtime_matrix" => { "status" => "VERIFIED" },
      "fail_closed_controls" => { "status" => "VERIFIED" },
      "unchanged_app_baseline" => { "status" => "VERIFIED" },
      "upstream_experiments" => { "status" => "OBSERVED" }
    })
  end

  def test_empty_proved_claim_and_external_assumptions_do_not_pass
    report = RubyVowV00Baseline.fail_closed_controls
    assert_equal "VERIFIED", report.fetch("status"), report.inspect
    assert_equal 3, report.fetch("empty_proved_obligations_exit")
    assert_equal "UNKNOWN", report.fetch("external_assumptions_status")
    assert_equal "EXTERNAL_ASSUMPTIONS_PRESENT", report.fetch("external_assumptions_code")
  end

  def test_report_writer_creates_nested_capture_directories_and_rejects_escape
    Dir.mktmpdir("rubyvow-v00-output") do |root|
      destination = RubyVowV00Baseline.write_report({ "status" => "INCOMPLETE_CAPTURE" },
        "artifacts/nested/baseline.json", root: root)
      assert File.file?(destination)
      assert_equal "INCOMPLETE_CAPTURE", JSON.parse(File.read(destination)).fetch("status")
      assert_raises(ArgumentError) do
        RubyVowV00Baseline.write_report({}, "../outside.json", root: root)
      end
    end
  end

  def test_native_cruby_rails_pair_matches_the_environment_lock
    skip "portable CRuby 3.4 runtime is unavailable" unless File.file?(RUBY34)
    report = RubyVowV00Baseline.runtime_matrix(ROOT, RUBY34,
      JSON.parse(File.read(File.join(ROOT, "bootstrap.lock.json"))), 60)
    assert_equal "VERIFIED", report.fetch("status"), report.inspect
    assert_equal "3.4.13", report.dig("selected_combination", "ruby")
    assert_equal "8.0.5.2", report.dig("selected_combination", "rails")
    assert report.fetch("checks").values.all?
  end

  def test_unmodified_rails_app_baseline_and_controls_replay_in_a_temporary_copy
    skip "portable CRuby 3.4 runtime is unavailable" unless File.file?(RUBY34)
    report = RubyVowV00Baseline.rails_baseline(ROOT, RUBY34, 90)
    assert_equal "VERIFIED", report.fetch("status"), report.inspect
    assert_equal true, report.fetch("source_unchanged_after_run")
    assert_equal false, report.dig("controls", "rubyvow_loaded")
    assert_equal({ "status" => 403, "db_state" => "pending" }, report.dig("controls", "cross_tenant_admin"))
    assert_equal({ "status" => 204, "db_state" => "approved" }, report.dig("controls", "same_tenant_owner"))
    assert_equal({ "status" => 204, "db_state" => "approved" }, report.dig("controls", "unsafe_mutant_control"))
  end

  def test_mutated_temporary_app_fails_the_unchanged_baseline_control
    skip "portable CRuby 3.4 runtime is unavailable" unless File.file?(RUBY34)
    Dir.mktmpdir("rubyvow-v00-mutant") do |root|
      source = File.join(ROOT, "test", "fixtures", "t12_rails_policy")
      destination = File.join(root, "test", "fixtures", "t12_rails_policy")
      FileUtils.mkdir_p(File.dirname(destination))
      FileUtils.cp_r(source, destination)
      policy = File.join(destination, "app", "policies", "document_policy.rb")
      body = File.read(policy)
      File.write(policy, body.sub("    return false unless actor.tenant_id == document.tenant_id\n", ""))

      report = RubyVowV00Baseline.rails_baseline(root, RUBY34, 90)
      assert_equal "REJECTED", report.fetch("status"), report.inspect
      assert_equal 204, report.dig("controls", "cross_tenant_admin", "status")
      assert_equal "approved", report.dig("controls", "cross_tenant_admin", "db_state")
      assert_equal true, report.fetch("source_unchanged_after_run")
    end
  end

  private

  def git!(root, *arguments)
    stdout, stderr, status = Open3.capture3("git", "-C", root, *arguments)
    assert status.success?, "git #{arguments.join(' ')} failed: #{stderr}"
    stdout
  end
end
