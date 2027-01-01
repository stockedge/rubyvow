# frozen_string_literal: true

require "minitest/autorun"
require "pathname"
require "tmpdir"
require "fileutils"
require "open3"

class RV31ResultRailsIntegrationTest < Minitest::Test
  ROOT = Pathname(__dir__).join("../..").realpath
  FIXTURE = ROOT.join("test/fixtures/t12_rails_policy")
  HARNESS = <<~'RUBY'
    app_root = ARGV.fetch(0)
    ENV["RAILS_ENV"] = "test"
    Dir.chdir(app_root)
    require File.join(app_root, "config/environment")
    require "rubyvow/runtime/result"
    ActiveRecord::Schema.define do
      create_table(:result_checks, force: true) { |t| t.string :name, null: false }
    end
    class ResultCheck < ActiveRecord::Base; end

    captured = ResultCheck.transaction do
      ResultCheck.create!(name: "err-as-value")
      RubyVow::Runtime::Result.attempt(ArgumentError) { raise ArgumentError, "expected" }
    end
    abort "attempt did not return Err" unless captured.is_a?(RubyVow::Runtime::Result::Err)
    abort "Err value incorrectly rolled back transaction" unless ResultCheck.exists?(name: "err-as-value")

    begin
      ResultCheck.transaction do
        ResultCheck.create!(name: "unwrap-exception")
        RubyVow::Runtime::Result.unwrap!(captured)
      end
      abort "unwrap! did not rethrow Err"
    rescue ArgumentError => error
      abort "wrong unwrap! error" unless error.message == "expected"
    end
    abort "unwrap! exception did not rollback" if ResultCheck.exists?(name: "unwrap-exception")

    begin
      ResultCheck.transaction do
        ResultCheck.create!(name: "unselected-exception")
        RubyVow::Runtime::Result.attempt(ArgumentError) { raise "not selected" }
      end
      abort "unselected exception did not propagate"
    rescue RuntimeError => error
      abort "wrong unselected exception" unless error.message == "not selected"
    end
    abort "unselected exception did not rollback" if ResultCheck.exists?(name: "unselected-exception")
    puts "ERR_COMMITS=1 UNWRAP_ROLLS_BACK=1 UNSELECTED_ROLLS_BACK=1"
  RUBY

  def test_err_value_commits_but_unwrap_exception_rolls_back_in_real_rails
    ruby = ENV.fetch("RUBYVOW_RUBY")
    Dir.mktmpdir("rubyvow-t43-") do |tmp|
      app = File.join(tmp, "app")
      FileUtils.cp_r(FIXTURE, app)
      out, err, status = Open3.capture3(ruby, "-I", ROOT.join("lib").to_s, "-e", HARNESS, app)
      assert status.success?, "real Rails result harness failed:\n#{err}\n#{out}"
      assert_match(/ERR_COMMITS=1 UNWRAP_ROLLS_BACK=1 UNSELECTED_ROLLS_BACK=1/, out)
    end
  end
end
