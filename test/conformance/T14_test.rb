# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "prism"
require "tmpdir"
require "rubygems/package"
require_relative "../../lib/rubyvow/analysis/source_effects"
require_relative "../../lib/rubyvow/analysis/effect_inputs"

class T14Test < Minitest::Test
  def test_native_gem_and_c_extension_execute_normally_but_are_not_silently_verified
    prism_tree = Prism.parse("1 + 1")
    assert prism_tree.success?
    assert Gem.loaded_specs.key?("prism")
    assert_nil Digest::SHA256.method(:hexdigest).source_location
    assert_equal "80d511c2c2a1ab13796e85003e97cbaa482c9808df3f2bf8610f16f2001b5617",
                 Digest::SHA256.hexdigest("rubyvow")

    prism_source = <<~RUBY
      class NativeBoundary
        def parse(source)
          Prism.parse(source)
        end
      end
    RUBY
    prism_result = RubyVow::Analysis::SourceEffects.analyze(
      prism_source, target: "NativeBoundary#parse", declared_effects: { reads: [], writes: [] },
      external_effects: {}
    )
    assert_equal "UNKNOWN", prism_result.fetch("status")
    assert_equal "Prism.parse", prism_result.dig("unresolved_calls", 0, "call")

    digest_source = <<~RUBY
      class NativeDigest
        def hash(value)
          Digest::SHA256.hexdigest(value)
        end
      end
    RUBY
    digest_result = RubyVow::Analysis::SourceEffects.analyze(
      digest_source, target: "NativeDigest#hash", declared_effects: { reads: [], writes: [] },
      external_effects: {}
    )
    assert_equal "UNKNOWN", digest_result.fetch("status")
    assert_equal "Digest::SHA256.hexdigest", digest_result.dig("unresolved_calls", 0, "call")
  end

  def test_trusted_external_effects_bind_target_package_version_and_distribution_digest
    Dir.mktmpdir("rubyvow-t14-trusted-boundary") do |dir|
      source_path = File.join(dir, "worker.rb")
      manifest_path = File.join(dir, "effects.json")
      artifact_path = File.join(dir, "trusted-fixture.gem")
      source = <<~RUBY
        class Worker
          def run
            Ledger.write
            1
          end
        end
      RUBY
      File.write(source_path, source)
      specification = Gem::Specification.new do |gem|
        gem.name = "trusted-fixture"
        gem.version = "1.2.3"
        gem.summary = "RV07 trusted boundary fixture"
        gem.authors = ["RubyVow"]
        gem.files = []
        gem.license = "MIT"
      end
      Gem::Package.build(specification, true, false, artifact_path)
      digest = Digest::SHA256.file(artifact_path).hexdigest
      record = {
        "id" => "ledger-write-v1",
        "target" => "Ledger.write",
        "effects" => { "needs" => [], "reads" => [], "writes" => ["ledger"], "fails" => [] },
        "dependencies" => [],
        "approved" => true,
        "revoked" => false,
        "package" => { "name" => "trusted-fixture", "version" => "1.2.3", "platform" => "ruby",
                       "artifact_path" => File.basename(artifact_path), "artifact_sha256" => digest },
        "approval_history" => [{ "event_id" => "ledger-write-v1:approval", "decision" => "approved",
                                 "approver" => "security-review", "timestamp" => "2026-12-30T00:00:00Z",
                                 "artifact_sha256" => digest }]
      }
      manifest = { "target" => "Worker#run",
                   "declared_effects" => { "needs" => [], "reads" => [], "writes" => ["ledger"], "fails" => [] },
                   "external_effects" => { "Ledger.write" => record } }
      File.write(manifest_path, JSON.generate(manifest))
      resolved = RubyVow::Analysis::EffectInputs.resolve(source_path, File.binread(source_path), manifest_path: manifest_path)
      result = RubyVow::Analysis::SourceEffects.analyze(resolved.fetch(:source), target: resolved.fetch(:target),
        declared_effects: resolved.fetch(:declared_effects), external_effects: resolved.fetch(:external_effects))
      assert_equal "CONDITIONAL", result.fetch("status"), result.inspect
      assert_equal ["ledger"], result.dig("observed_effects", "writes")

      wrong_version = Marshal.load(Marshal.dump(manifest))
      wrong_version["external_effects"]["Ledger.write"]["package"]["version"] = "9.9.9"
      File.write(manifest_path, JSON.generate(wrong_version))
      error = assert_raises(ArgumentError) do
        RubyVow::Analysis::EffectInputs.resolve(source_path, File.binread(source_path), manifest_path: manifest_path)
      end
      assert_match(/identity mismatch/, error.message)

      wrong_name = Marshal.load(Marshal.dump(manifest))
      wrong_name["external_effects"]["Ledger.write"]["package"]["name"] = "different-fixture"
      File.write(manifest_path, JSON.generate(wrong_name))
      error = assert_raises(ArgumentError) do
        RubyVow::Analysis::EffectInputs.resolve(source_path, File.binread(source_path), manifest_path: manifest_path)
      end
      assert_match(/identity mismatch/, error.message)

      wrong_digest = Marshal.load(Marshal.dump(manifest))
      wrong_digest["external_effects"]["Ledger.write"]["package"]["artifact_sha256"] = "0" * 64
      wrong_digest["external_effects"]["Ledger.write"]["approval_history"][0]["artifact_sha256"] = "0" * 64
      File.write(manifest_path, JSON.generate(wrong_digest))
      error = assert_raises(ArgumentError) do
        RubyVow::Analysis::EffectInputs.resolve(source_path, File.binread(source_path), manifest_path: manifest_path)
      end
      assert_match(/digest mismatch/, error.message)

      wrong_target = Marshal.load(Marshal.dump(manifest))
      wrong_target["external_effects"]["Ledger.write"]["target"] = "Other.write"
      File.write(manifest_path, JSON.generate(wrong_target))
      resolved = RubyVow::Analysis::EffectInputs.resolve(source_path, File.binread(source_path), manifest_path: manifest_path)
      mismatch = RubyVow::Analysis::SourceEffects.analyze(resolved.fetch(:source), target: resolved.fetch(:target),
        declared_effects: resolved.fetch(:declared_effects), external_effects: resolved.fetch(:external_effects))
      assert_equal "UNKNOWN", mismatch.fetch("status"), mismatch.inspect
      assert_match(/target mismatch/, mismatch.dig("unresolved_calls", 0, "reason"))
    end
  end
end
