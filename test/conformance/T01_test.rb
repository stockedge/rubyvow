# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "digest"
require "open3"
require "rbconfig"

class RubyVowT01PassThroughTest < Minitest::Test
  def test_ordinary_ruby_behavior_and_file_are_unchanged_after_loading_gem
    Dir.mktmpdir("rubyvow-t01") do |dir|
      source_path = File.join(dir, "ordinary.rb")
      source = File.binread(File.expand_path("fixtures/T01_ordinary.rb", __dir__))
      File.binwrite(source_path, source)
      before_digest = Digest::SHA256.file(source_path).hexdigest
      baseline_path = File.join(dir, "baseline.side")
      loaded_path = File.join(dir, "loaded.side")
      baseline = run_fixture(source_path, baseline_path, with_gem: false)
      loaded = run_fixture(source_path, loaded_path, with_gem: true)
      assert_equal before_digest, Digest::SHA256.file(source_path).hexdigest, "gem loading must not edit user source"
      assert_equal baseline.fetch(:stdout), loaded.fetch(:stdout), "stdout and caught exception must match"
      assert_equal baseline.fetch(:stderr), loaded.fetch(:stderr)
      assert_equal baseline.fetch(:status), loaded.fetch(:status)
      assert_equal File.binread(baseline_path), File.binread(loaded_path), "observed side effects must match"
      assert_equal 0, baseline.fetch(:status).exitstatus
    end
  end

  private

  def run_fixture(source_path, side_path, with_gem:)
    env = { "RUBYVOW_T01_SIDE_EFFECT" => side_path }
    argv = [RbConfig.ruby]
    argv.concat(["-I", File.expand_path("../../lib", __dir__), "-r", "rubyvow"]) if with_gem
    argv << source_path
    stdout, stderr, status = Open3.capture3(env, *argv)
    { stdout: stdout, stderr: stderr, status: status }
  end
end
