# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fileutils"
require_relative "../../lib/rubyvow/evidence_checker"
require_relative "../../lib/rubyvow/core"
require_relative "../../lib/rubyvow/runtime/proof_binding"

module RubyVow
  module T18StaticDependencyFixture
    def self.entry
      RubyVow::T18StaticDependencyFixture.helper
    end

    def self.helper
      true
    end

    def self.missing
      RubyVow::T18StaticDependencyFixture.not_defined
    end

    def self.missing_self
      undefined_static_dependency
    end
  end
end

class T18EvidenceInvalidationTest < Minitest::Test
  def test_source_change_invalidates_saved_obligation_coverage
    Dir.mktmpdir("rubyvow-t18") do |dir|
      path = File.join(dir, "policy.rbv")
      original = <<~RUBY
        # rubyvow: 1
        class Policy
          verified def self.value(x: Integer) -> Integer
            pure
            ensures result == x
            x
          end
        end
      RUBY
      changed = original.sub("ensures result == x", "ensures result == result")
      File.write(path, original)
      source = RubyVow::EvidenceChecker.expected_from_source(path)
      report = {
        "target" => source[:obligations].map { |o| o["target"] }.uniq,
        "policy_digest" => source[:digest],
        "checker_digest" => RubyVow::Core.checker_digest,
        "environment_digest" => RubyVow::Core.environment_digest,
        "input_manifest" => [{ "path" => File.expand_path(path), "digest" => source[:digest] }],
        "expected_keys" => source[:obligations].map { |o| o["id"] },
        "checked_keys" => [],
        "obligations" => source[:obligations].map do |o|
          { "id" => o["id"], "claim" => "requires -> #{o['claim']}", "status" => "UNKNOWN", "source_digest" => source[:digest] }
        end
      }
      assert RubyVow::EvidenceChecker.verify(path, report)[:valid]
      File.write(path, changed)
      stale = RubyVow::EvidenceChecker.verify(path, report)
      refute stale[:valid]
      assert_includes stale[:errors], "SOURCE_DIGEST_MISMATCH"
      assert stale[:errors].any? { |e| e.start_with?("CLAIM_MISMATCH:") }
    end
  end

  def test_checker_version_and_runtime_configuration_change_invalidate_evidence
    Dir.mktmpdir("rubyvow-t18-config") do |dir|
      path = File.join(dir, "policy.rbv")
      File.write(path, <<~RUBY)
        # rubyvow: 1
        class Policy
          verified def self.value(x: Integer) -> Integer
            pure
            ensures result == x
            x
          end
        end
      RUBY
      report = valid_report(path)
      report["checker_digest"] = "old-checker-version"
      assert_includes RubyVow::EvidenceChecker.verify(path, report)[:errors], "CHECKER_DIGEST_MISMATCH"
      report = valid_report(path)
      prior = ENV["RUBYVOW_Z3"]
      ENV["RUBYVOW_Z3"] = "changed-z3-configuration"
      assert_includes RubyVow::EvidenceChecker.verify(path, report)[:errors], "ENVIRONMENT_DIGEST_MISMATCH"
    ensure
      prior ? ENV["RUBYVOW_Z3"] = prior : ENV.delete("RUBYVOW_Z3")
    end
  end

  def test_runtime_prepend_changes_checker_digest
    Dir.mktmpdir("rubyvow-t18-prepend") do |dir|
      path = File.join(dir, "policy.rbv")
      File.write(path, "# rubyvow: 1\nclass Policy; verified def self.value(x: Integer) -> Integer; ensures result == x; x; end; end\n")
      report = valid_report(path)
      injected = Module.new { define_method(:check) { |_path, **_opts| { status: "PROVED" } } }
      RubyVow::Core.singleton_class.prepend(injected)
      assert_includes RubyVow::EvidenceChecker.verify(path, report)[:errors], "CHECKER_DIGEST_MISMATCH"
    ensure
      injected&.remove_method(:check) if injected&.instance_methods(false)&.include?(:check)
    end
  end

  def test_core_identity_change_invalidates_old_digest
    Dir.mktmpdir("rubyvow-t18-reload") do |dir|
      path = File.join(dir, "policy.rbv")
      File.write(path, <<~RUBY)
        # rubyvow: 1
        class Policy
          verified def self.value(x: Integer) -> Integer
            pure
            ensures result == x
            x
          end
        end
      RUBY
      report = valid_report(path)
      prior_identity = RubyVow::Core.method(:identity)
      RubyVow::Core.define_singleton_method(:identity) { 'f' * 64 }
      assert_includes RubyVow::EvidenceChecker.verify(path, report)[:errors], "CHECKER_DIGEST_MISMATCH"
    ensure
      RubyVow::Core.define_singleton_method(:identity, prior_identity) if prior_identity
    end
  end

  def test_runtime_binding_invalidates_a_changed_method_lookup_order
    Object.const_set(:T18LookupBindingTarget, Class.new do
      def self.allowed? = true
    end)
    binding = RubyVow::Runtime::ProofBinding.capture(target: "T18LookupBindingTarget.allowed?")
    assert_equal "BOUND", binding.fetch("status")
    assert binding.frozen?
    assert binding.fetch("material").frozen?
    refute binding.fetch("material").key?("runtime_configuration")
    GC.start
    assert_equal "VALID", RubyVow::Runtime::ProofBinding.validate(binding).fetch("status")
    assert_equal true, RubyVow::Runtime::ProofBinding.guard(binding) { T18LookupBindingTarget.allowed? }

    old_location = T18LookupBindingTarget.method(:allowed?).source_location
    replacement = eval("proc { true }", TOPLEVEL_BINDING, old_location.fetch(0), old_location.fetch(1))
    T18LookupBindingTarget.define_singleton_method(:allowed?, &replacement)
    assert_equal old_location, T18LookupBindingTarget.method(:allowed?).source_location
    GC.start
    assert_equal "STALE", RubyVow::Runtime::ProofBinding.validate(binding).fetch("status")

    binding = RubyVow::Runtime::ProofBinding.capture(target: "T18LookupBindingTarget.allowed?")

    prepended = Module.new { def allowed? = false }
    T18LookupBindingTarget.singleton_class.prepend(prepended)
    stale = RubyVow::Runtime::ProofBinding.validate(binding)
    assert_equal "STALE", stale.fetch("status")
    assert_includes stale.fetch("reason"), "lookup order"
    assert_raises(RubyVow::Runtime::ProofBinding::StaleProofBinding) do
      RubyVow::Runtime::ProofBinding.guard(binding) { flunk "stale method was called" }
    end
  ensure
    Object.send(:remove_const, :T18LookupBindingTarget) if Object.const_defined?(:T18LookupBindingTarget, false)
  end

  def test_runtime_binding_requires_explicit_resolvable_callee_targets
    Object.const_set(:T18CallerBindingTarget, Class.new do
      def self.call = true
    end)
    unresolved = RubyVow::Runtime::ProofBinding.capture(
      target: "T18CallerBindingTarget.call", dependencies: ["T18MissingCallee#run"]
    )
    assert_equal "UNKNOWN", unresolved.fetch("status")
    assert_includes unresolved.fetch("reason"), "constant is unresolved"

    Object.const_set(:T18CalleeBindingTarget, Class.new do
      def run = true
    end)
    bound = RubyVow::Runtime::ProofBinding.capture(
      target: "T18CallerBindingTarget.call", dependencies: ["T18CalleeBindingTarget#run"]
    )
    assert_equal "BOUND", bound.fetch("status")
    T18CalleeBindingTarget.prepend(Module.new { def run = false })
    assert_equal "STALE", RubyVow::Runtime::ProofBinding.validate(bound).fetch("status")
    releasable = RubyVow::Runtime::ProofBinding.capture(target: "T18CallerBindingTarget.call")
    assert RubyVow::Runtime::ProofBinding.release!(releasable)
    assert_equal "UNKNOWN", RubyVow::Runtime::ProofBinding.validate(releasable).fetch("status")
  ensure
    Object.send(:remove_const, :T18CallerBindingTarget) if Object.const_defined?(:T18CallerBindingTarget, false)
    Object.send(:remove_const, :T18CalleeBindingTarget) if Object.const_defined?(:T18CalleeBindingTarget, false)
  end

  def test_static_binding_discovers_rubyvow_calls_and_fails_closed_on_missing_target
    binding = RubyVow::Runtime::ProofBinding.capture_static(
      target: "RubyVow::T18StaticDependencyFixture.entry")
    assert_equal "BOUND", binding.fetch("status")
    assert_includes binding.dig("material", "dependencies"),
      "RubyVow::T18StaticDependencyFixture.helper"
    assert_equal "VALID", RubyVow::Runtime::ProofBinding.validate(binding).fetch("status")

    missing = RubyVow::Runtime::ProofBinding.capture_static(
      target: "RubyVow::T18StaticDependencyFixture.missing")
    assert_equal "UNKNOWN", missing.fetch("status")
    assert_match(/lookup failed/, missing.fetch("reason"))

    missing_self = RubyVow::Runtime::ProofBinding.capture_static(
      target: "RubyVow::T18StaticDependencyFixture.missing_self")
    assert_equal "UNKNOWN", missing_self.fetch("status")
    assert_match(/static dependency scan is unavailable/, missing_self.fetch("reason"))
  ensure
    RubyVow::Runtime::ProofBinding.release!(binding) if binding
  end

  def test_runtime_binding_does_not_trigger_constant_autoload
    Dir.mktmpdir("rubyvow-t18-autoload") do |dir|
      marker = File.join(dir, "autoload-ran")
      path = File.join(dir, "lazy_target.rb")
      File.write(path, "File.write(#{marker.inspect}, 'loaded')\nclass T18LazyBindingTarget; def self.allowed? = true; end\n")
      Object.autoload(:T18LazyBindingTarget, path)
      result = RubyVow::Runtime::ProofBinding.capture(target: "T18LazyBindingTarget.allowed?")
      assert_equal "UNKNOWN", result.fetch("status")
      refute File.exist?(marker)
    ensure
      Object.send(:remove_const, :T18LazyBindingTarget) if Object.autoload?(:T18LazyBindingTarget)
    end
  end

  def test_runtime_binding_invalidates_a_changed_ruby_implementation_file
    Dir.mktmpdir("rubyvow-t18-runtime-source") do |dir|
      path = File.join(dir, "runtime_policy.rb")
      File.write(path, "class T18SourceBindingTarget; def self.allowed?; true; end; end\n")
      load path
      binding = RubyVow::Runtime::ProofBinding.capture(target: "T18SourceBindingTarget.allowed?")
      assert_equal "VALID", RubyVow::Runtime::ProofBinding.validate(binding).fetch("status")
      File.write(path, "class T18SourceBindingTarget; def self.allowed?; false; end; end\n")
      assert_equal "STALE", RubyVow::Runtime::ProofBinding.validate(binding).fetch("status")
    ensure
      Object.send(:remove_const, :T18SourceBindingTarget) if Object.const_defined?(:T18SourceBindingTarget, false)
    end
  end

  def test_runtime_binding_invalidates_changed_loaded_gem_and_native_feature_bytes
    Dir.mktmpdir("rubyvow-t18-runtime-gem") do |dir|
      gem_root = File.join(dir, "gems", "t18-native-fixture-1.0")
      feature_path = File.join(gem_root, "lib", "t18_native_fixture.so")
      gemspec_path = File.join(dir, "specifications", "t18-native-fixture-1.0.gemspec")
      FileUtils.mkdir_p(File.dirname(feature_path))
      FileUtils.mkdir_p(File.dirname(gemspec_path))
      File.binwrite(feature_path, "native-fixture-v1")
      File.write(gemspec_path, "Gem::Specification.new('t18-native-fixture', '1.0')\n")
      spec = Struct.new(:name, :version, :platform, :full_gem_path, :loaded_from).new(
        "t18-native-fixture", "1.0", "ruby", gem_root, gemspec_path
      )
      existing_spec = Gem.loaded_specs[spec.name]
      Gem.loaded_specs[spec.name] = spec
      $LOADED_FEATURES << feature_path

      Object.const_set(:T18GemBindingTarget, Class.new do
        def self.allowed? = true
      end)
      binding = RubyVow::Runtime::ProofBinding.capture(target: "T18GemBindingTarget.allowed?")
      assert_equal "BOUND", binding.fetch("status")
      File.binwrite(feature_path, "native-fixture-v2")
      assert_equal "STALE", RubyVow::Runtime::ProofBinding.validate(binding).fetch("status")
    ensure
      Gem.loaded_specs.delete(spec.name) if spec
      Gem.loaded_specs[spec.name] = existing_spec if spec && existing_spec
      $LOADED_FEATURES.delete(feature_path) if feature_path
      Object.send(:remove_const, :T18GemBindingTarget) if Object.const_defined?(:T18GemBindingTarget, false)
    end
  end

  private

  def valid_report(path)
    source = RubyVow::EvidenceChecker.expected_from_source(path)
    { "target" => source[:obligations].map { |o| o["target"] }.uniq,
      "policy_digest" => source[:digest], "checker_digest" => RubyVow::Core.checker_digest,
      "environment_digest" => RubyVow::Core.environment_digest,
      "input_manifest" => [{ "path" => File.expand_path(path), "digest" => source[:digest] }],
      "expected_keys" => source[:obligations].map { |o| o["id"] }, "checked_keys" => [],
      "obligations" => source[:obligations].map do |o|
        { "id" => o["id"], "claim" => "requires -> #{o['claim']}", "status" => "UNKNOWN", "source_digest" => source[:digest] }
      end }
  end
end
