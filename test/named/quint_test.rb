# frozen_string_literal: true

require "minitest/autorun"
require_relative "suite_support"

class NamedQuintTest < Minitest::Test
  include NamedSuiteSupport

  def test_quint_replay_and_all_rails_state_operation_pairs
    quint = ENV["RUBYVOW_QUINT"]
    assert quint && File.file?(quint), "quint named suite requires an explicit Quint CLI path"
    output, error, status = Open3.capture3(quint, "--version")
    assert status.success?, "Quint CLI failed to launch: #{error}"
    assert_match(/\A\d+\.\d+\.\d+\s*\z/, output)
    run_conformance("T32_test.rb")
  end
end
