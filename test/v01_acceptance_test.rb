# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require "fileutils"
require_relative "../lib/rubyvow/cli"

class V01AcceptanceTest < Minitest::Test
  def test_verified_build_refuses_a_preexisting_output_path
    Dir.mktmpdir("rubyvow-v01-collision") do |root|
      evidence = File.join(root, "evidence.json")
      manifest = File.join(root, "manifest.json")
      output = File.join(root, "existing-output")
      File.write(evidence, "{}\n")
      File.write(manifest, "{}\n")
      File.write(output, "preserve me")

      checker = RubyVow::DependencyClosure.method(:check)
      RubyVow::DependencyClosure.define_singleton_method(:check) do |**_arguments|
        { status: "VALID", valid: true, generated_artifacts: [] }
      end
      stdout, = capture_io do
        @exit_code = RubyVow::CLI.build_verified({ verified: true, evidence: evidence,
          manifest: manifest, output: output, format: "json" })
      end

      assert_equal 2, @exit_code
      assert_equal "BUILD_OUTPUT_EXISTS", JSON.parse(stdout).dig("errors", 0, "code")
      assert_equal "preserve me", File.read(output)
    ensure
      RubyVow::DependencyClosure.define_singleton_method(:check, checker) if checker
    end
  end
end
