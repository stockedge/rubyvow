# frozen_string_literal: true

require "open3"
require "pathname"

module NamedSuiteSupport
  ROOT = Pathname(__dir__).join("../..").realpath

  def run_conformance(file)
    ruby = ENV["RUBYVOW_RUBY"]
    assert ruby && File.file?(ruby), "named suites require RUBYVOW_RUBY"
    stdout, stderr, status = Open3.capture3(ruby, "-I", ROOT.join("lib").to_s,
                                            ROOT.join("test/conformance", file).to_s)
    assert status.success?, "#{file} failed:\n#{stderr}\n#{stdout}"
    assert_match(/\d+ runs, \d+ assertions, 0 failures, 0 errors, 0 skips/, stdout + stderr)
    stdout + stderr
  end
end
