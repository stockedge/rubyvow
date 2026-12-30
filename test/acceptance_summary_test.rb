# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rubyvow/acceptance"

class AcceptanceSummaryTest < Minitest::Test
  ProcessStatus = Struct.new(:ok) do
    def success? = ok
  end

  def test_end_to_end_counts_only_outer_minitest_summary_after_embedded_child_output
    child_summary = "2 runs, 18 assertions, 0 failures, 0 errors, 0 skips"
    output = <<~TEXT
      nested child diagnostic:
      #{child_summary}
      another duplicate child report: #{child_summary}
      1 runs, 48 assertions, 0 failures, 0 errors, 0 skips
    TEXT
    result = RubyVow::Acceptance.summarize_outputs(
      "end-to-end",
      ["test/named/end_to_end_test.rb"],
      [[output, "", ProcessStatus.new(true)]]
    )
    assert_equal 1, result[:expected]
    assert_equal 1, result[:executed]
    assert_equal 48, result[:assertions]
    assert_equal 0, result[:failed]
    assert_equal 0, result[:skipped]
  end

  def test_t37_is_not_accepted_without_all_hash_pinned_artifacts
    previous = ENV["RUBYVOW_T37_ARTIFACT_DIR"]
    Dir.mktmpdir("rubyvow-empty-t37") do |directory|
      ENV["RUBYVOW_T37_ARTIFACT_DIR"] = directory
      refute RubyVow::Acceptance.supported_suite?("t37")
    end
  ensure
    previous ? ENV["RUBYVOW_T37_ARTIFACT_DIR"] = previous : ENV.delete("RUBYVOW_T37_ARTIFACT_DIR")
  end

  def test_t37_preflight_requires_pinned_lock_artifacts_and_isolated_gem_home
    prior_artifacts = ENV["RUBYVOW_T37_ARTIFACT_DIR"]
    prior_home = ENV["RUBYVOW_T37_GEM_HOME"]
    Dir.mktmpdir("rubyvow-t37-preflight") do |dir|
      artifact_dir = File.join(dir, "artifacts")
      gem_home = File.join(dir, "gem-home")
      Dir.mkdir(artifact_dir)
      Dir.mkdir(gem_home)
      ENV["RUBYVOW_T37_ARTIFACT_DIR"] = artifact_dir
      ENV["RUBYVOW_T37_GEM_HOME"] = gem_home
      refute RubyVow::Acceptance.t37_artifacts_available?

      lock = JSON.parse(File.read(File.expand_path("../test/fixtures/spec_packages/t37_runtime_lock.json", __dir__)))
      lock.fetch("packages").each do |package|
        File.write(File.join(artifact_dir, package.fetch("artifact")), "pinned")
      end
      refute RubyVow::Acceptance.t37_artifacts_available?, "unverified artifact bytes must not satisfy T37 preflight"
    end
  ensure
    ENV["RUBYVOW_T37_ARTIFACT_DIR"] = prior_artifacts
    ENV["RUBYVOW_T37_GEM_HOME"] = prior_home
  end
end
