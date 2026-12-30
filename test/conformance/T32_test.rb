# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "pathname"

class T32QuintRailsGateTest < Minitest::Test
  ROOT = Pathname(__dir__).join("../..").realpath
  SUITE = "test/integration/rv20_quint_rails_integration_test.rb"

  def test_real_quint_and_rails_grid_with_replayed_shortest_mutants
    ruby = ENV["RUBYVOW_RUBY"]
    quint = ENV["RUBYVOW_QUINT"]
    assert ruby && File.file?(ruby), "T32 requires RUBYVOW_RUBY pointing to isolated Ruby with Rails/sqlite3"
    assert quint && File.file?(quint), "T32 requires RUBYVOW_QUINT pointing to a real Quint CLI"
    out, err, status = Open3.capture3(ruby, "-I", ROOT.join("lib").to_s, ROOT.join(SUITE).to_s)
    assert status.success?, "#{SUITE} failed:\n#{err}\n#{out}"
    assert_match(/QUINT=\d+\.\d+\.\d+ GRID=12 COUNTEREXAMPLES=REPLAYED SHORTEST=1,2 CASES=pending\/pay,pending\/ship,pending\/cancel,paid\/pay,paid\/ship,paid\/cancel,shipped\/pay,shipped\/ship,shipped\/cancel,cancelled\/pay,cancelled\/ship,cancelled\/cancel/, out)
    assert_match(/1 runs, \d+ assertions, 0 failures, 0 errors, 0 skips/, out)
  end
end
