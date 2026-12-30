# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "stringio"
require "fileutils"
require_relative "../../lib/rubyvow/acceptance"

class T53AtomicAcceptancePublicationTest < Minitest::Test
  def test_atomic_write_replaces_complete_output
    Dir.mktmpdir("rubyvow-t53") do |dir|
      path = File.join(dir, "final.json")
      File.write(path, "old complete report\n")
      RubyVow::Acceptance.atomic_write(path, "new complete report\n")
      assert_equal "new complete report\n", File.read(path)
      refute File.exist?(path + ".lock")
      assert_empty Dir.glob(File.join(dir, ".final.json.tmp-*"))
    end
  end

  def test_concurrent_writer_lock_preserves_existing_output
    Dir.mktmpdir("rubyvow-t53") do |dir|
      path = File.join(dir, "final.json")
      lock = path + ".lock"
      File.write(path, "previous report\n")
      File.write(lock, "another process owns this lock")
      error = assert_raises(RuntimeError) { RubyVow::Acceptance.atomic_write(path, "candidate report\n") }
      assert_match(/concurrent writer/, error.message)
      assert_equal "previous report\n", File.read(path)
      assert File.exist?(lock)
    end
  end

  def test_interrupted_rename_leaves_prior_output_and_cleans_temp
    Dir.mktmpdir("rubyvow-t53") do |dir|
      path = File.join(dir, "final.json")
      File.write(path, "previous report\n")
      singleton = File.singleton_class
      original_rename = singleton.instance_method(:rename)
      singleton.define_method(:rename) { |_source, _destination| raise IOError, "injected publication interruption" }
      begin
        assert_raises(IOError) { RubyVow::Acceptance.atomic_write(path, "partial candidate\n") }
      ensure
        singleton.define_method(:rename, original_rename)
      end
      assert_equal "previous report\n", File.read(path)
      refute File.exist?(path + ".lock")
      assert_empty Dir.glob(File.join(dir, ".final.json.tmp-*"))
    end
  end

  def test_unsupported_suite_publication_cannot_become_proved
    Dir.mktmpdir("rubyvow-t53") do |dir|
      prior_quint = ENV["RUBYVOW_QUINT"]
      ENV["RUBYVOW_QUINT"] = File.join(dir, "missing-quint")
      path = File.join(dir, "final.json")
      File.write(path, JSON.generate(schema: 3, status: "PROVED", run_id: "stale-success"))
      old = $stdout
      $stdout = StringIO.new
      code = RubyVow::Acceptance.run(["--suite", "end-to-end", "--output", path])
      report = JSON.parse(File.read(path))
      assert_equal 3, code
      assert_equal "UNKNOWN", report.fetch("status")
      refute_equal "PROVED", report.fetch("status")
      assert_equal "UNSUPPORTED", report.fetch("suites").fetch(0).fetch("status")
    ensure
      $stdout = old
      ENV["RUBYVOW_QUINT"] = prior_quint
    end
  end

  def test_default_all_uses_full_scope_without_product_version_and_base_profile_stays_available
    previous = RubyVow::Acceptance.method(:run_test_suite)
    previous_supported = RubyVow::Acceptance.method(:supported_suite?)
    RubyVow::Acceptance.define_singleton_method(:run_test_suite) do |name|
      { name: name, status: "PROVED", expected: 1, executed: 1, failed: 0, skipped: 0 }
    end
    RubyVow::Acceptance.define_singleton_method(:supported_suite?) { |_name| true }
    output = StringIO.new
    old_stdout = $stdout
    $stdout = output
    assert_equal 0, RubyVow::Acceptance.run([])
    full = JSON.parse(output.string)
    assert_equal RubyVow::Acceptance::SUITES.sort, full.fetch("suites").map { |suite| suite.fetch("name") }.sort
    assert_equal "full-spec", full.fetch("target")

    output = StringIO.new
    $stdout = output
    RubyVow::Acceptance.define_singleton_method(:run_test_suite) do |name|
      { name: name, status: "TESTED", expected: 1, executed: 1, failed: 0, skipped: 0 }
    end
    assert_equal 0, RubyVow::Acceptance.run(["--profile", "base", "--all"])
    base = JSON.parse(output.string)
    assert_equal "base", base.fetch("profile")
    assert_equal RubyVow::Acceptance::BASE_SUITES.sort, base.fetch("suites").map { |suite| suite.fetch("name") }.sort
    assert_equal "full-spec", base.fetch("target")
  ensure
    $stdout = old_stdout if old_stdout
    RubyVow::Acceptance.define_singleton_method(:run_test_suite, previous) if previous
    RubyVow::Acceptance.define_singleton_method(:supported_suite?, previous_supported) if previous_supported
  end

  def test_unknown_legacy_target_is_rejected
    old_stdout = $stdout
    output = StringIO.new
    $stdout = output
    assert_equal 2, RubyVow::Acceptance.run(["--target", "future-version"])
    report = JSON.parse(output.string)
    assert_equal "ERROR", report.fetch("status")
    assert_match(/unknown target compatibility value/, report.dig("errors", 0, "message"))
  ensure
    $stdout = old_stdout if old_stdout
  end
end
