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
end
