# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "tmpdir"
require "stringio"
require "fileutils"
require_relative "../../lib/rubyvow"
require_relative "../support/installed_rubyvow"

class T37LocalContractPackageSubsetTest < Minitest::Test
  include InstalledRubyVow
  def test_install_list_and_audit_lock_files_without_granting_trust
    Dir.mktmpdir("rubyvow-t37") do |root|
      source = package(root)
      store = File.join(root, "store")
      installed = RubyVow::SpecPackages.install(source, store: store)
      assert_equal "TESTED", installed.fetch("status")
      refute installed.fetch("trusted")
      listed = RubyVow::SpecPackages.list(store: store)
      assert_equal 1, listed.fetch("packages").length
      refute listed.dig("packages", 0, "trusted")
      audited = RubyVow::SpecPackages.audit(store: store)
      assert_equal "TESTED", audited.fetch("status")
      refute audited.fetch("trusted")
      refute audited.dig("packages", 0, "verified")
    end
  end

  def test_audit_detects_tampered_artifact_and_install_rejects_version_or_trust_forgery
    Dir.mktmpdir("rubyvow-t37-tamper") do |root|
      source = package(root)
      store = File.join(root, "store")
      installed = RubyVow::SpecPackages.install(source, store: store)
      artifact = Dir[File.join(installed.fetch("package_path"), "payload", "artifact-*")].fetch(0)
      File.write(artifact, "replaced gem bytes")
      audit = RubyVow::SpecPackages.audit(store: store)
      assert_equal "ERROR", audit.fetch("status")
      assert_includes audit.dig("packages", 0, "reason_codes"), "PACKAGE_INTEGRITY_FAILED"

      manifest = JSON.parse(File.read(source))
      manifest["gem"]["version"] = "9.0.0"
      bad_version = File.join(root, "bad-version.json")
      File.write(bad_version, JSON.generate(manifest))
      assert_equal "ERROR", RubyVow::SpecPackages.install(bad_version, store: File.join(root, "bad-store")).fetch("status")
      manifest["gem"]["version"] = "1.2.3"
      manifest["trusted"] = true
      forged = File.join(root, "forged.json")
      File.write(forged, JSON.generate(manifest))
      assert_equal "ERROR", RubyVow::SpecPackages.install(forged, store: File.join(root, "forged-store")).fetch("status")
      manifest.delete("trusted")
      manifest["contracts"] = { "path" => "missing-contracts.json", "sha256" => "a" * 64 }
      missing = File.join(root, "missing.json")
      File.write(missing, JSON.generate(manifest))
      assert_equal "ERROR", RubyVow::SpecPackages.install(missing, store: File.join(root, "missing-store")).fetch("status")
    end
  end

  def test_cli_specs_install_list_audit_round_trip
    Dir.mktmpdir("rubyvow-t37-cli") do |root|
      manifest = package(root)
      store = File.join(root, "store")
      ["install", "list", "audit"].each do |action|
        previous = $stdout
        output = StringIO.new
        $stdout = output
        args = ["specs", action]
        args << manifest if action == "install"
        code = RubyVow::CLI.run(args + ["--store", store, "--format", "json"])
        assert_equal 0, code, action
        assert_equal "TESTED", JSON.parse(output.string).fetch("status")
      ensure
        $stdout = previous
      end
    end
  end

  def test_four_real_dependency_families_round_trip_with_artifact_locked_metadata
    fixture_root = File.expand_path("../fixtures/spec_packages", __dir__)
    artifact_dir = t37_artifact_dir
    fixture = JSON.parse(File.read(File.join(fixture_root, "real_families.json")))
    Dir.mktmpdir("rubyvow-t37-real") do |root|
      fixture.fetch("families").each do |family|
        source = real_family_manifest(artifact_dir, family, root)
        installed = RubyVow::SpecPackages.install(source, store: File.join(root, "store"))
        assert_equal "TESTED", installed.fetch("status"), family.fetch("family")
        refute installed.fetch("trusted"), family.fetch("family")
      end
      listed = RubyVow::SpecPackages.list(store: File.join(root, "store"))
      assert_equal %w[active_record authorization job native_extension], listed.fetch("packages").map { |item| item.fetch("family") }.sort
      listed.fetch("packages").each do |item|
        refute item.fetch("trusted")
        expected = fixture.fetch("families").find { |family| family.fetch("family") == item.fetch("family") }
        assert_equal expected.fetch("platform"), item.dig("gem", "platform")
        assert_equal expected.fetch("dependencies"), item.fetch("dependencies")
      end
      audited = RubyVow::SpecPackages.audit(store: File.join(root, "store"))
      assert_equal "TESTED", audited.fetch("status")
      assert_equal 4, audited.fetch("packages").length
      audited.fetch("packages").each do |item|
        assert_equal "TESTED", item.fetch("status")
        refute item.fetch("trusted")
        refute item.fetch("verified")
      end
    end
  end

  def test_real_artifact_platform_and_dependency_spoofs_are_rejected
    fixture_root = File.expand_path("../fixtures/spec_packages", __dir__)
    artifact_dir = t37_artifact_dir
    family = JSON.parse(File.read(File.join(fixture_root, "real_families.json"))).fetch("families").find { |entry| entry.fetch("family") == "authorization" }
    Dir.mktmpdir("rubyvow-t37-spoof") do |root|
      source = real_family_manifest(artifact_dir, family, root)
      manifest = JSON.parse(File.read(source))
      manifest.fetch("dependencies").clear
      spoofed_dependencies = File.join(root, "dependencies.json")
      File.write(spoofed_dependencies, JSON.pretty_generate(manifest))
      assert_equal "ERROR", RubyVow::SpecPackages.install(spoofed_dependencies, store: File.join(root, "dep-store")).fetch("status")

      manifest = JSON.parse(File.read(source))
      manifest.fetch("gem")["platform"] = "x86_64-linux"
      spoofed_platform = File.join(root, "platform.json")
      File.write(spoofed_platform, JSON.pretty_generate(manifest))
      assert_equal "ERROR", RubyVow::SpecPackages.install(spoofed_platform, store: File.join(root, "platform-store")).fetch("status")

      manifest = JSON.parse(File.read(source))
      manifest.fetch("gem")["version"] = "2.5.3"
      manifest.fetch("gem")["version_range"] = ">= 2.0, < 3.0"
      spoofed_version = File.join(root, "version.json")
      File.write(spoofed_version, JSON.pretty_generate(manifest))
      assert_equal "ERROR", RubyVow::SpecPackages.install(spoofed_version, store: File.join(root, "version-store")).fetch("status")
    end
  end

  def test_package_claiming_proved_contract_is_still_not_a_verified_contract_route
    Dir.mktmpdir("rubyvow-t37-contract-claim") do |root|
      source = package(root)
      manifest = JSON.parse(File.read(source))
      contracts_path = File.join(root, manifest.dig("contracts", "path"))
      claimed = { "schema" => 3, "target" => ["Example#call"], "status" => "PROVED", "independent_checker" => true,
        "complete" => true, "replay_result" => "PROVED" }
      File.write(contracts_path, JSON.generate([claimed]))
      manifest.fetch("contracts")["sha256"] = Digest::SHA256.file(contracts_path).hexdigest
      File.write(source, JSON.pretty_generate(manifest))
      store = File.join(root, "store")
      installed = RubyVow::SpecPackages.install(source, store: store)
      assert_equal "TESTED", installed.fetch("status")
      refute installed.fetch("trusted")
      audited = RubyVow::SpecPackages.audit(store: store)
      assert_equal "TESTED", audited.fetch("status")
      refute audited.fetch("trusted")
      refute audited.dig("packages", 0, "verified")
      assert_equal "file integrity and declared metadata only", audited.dig("packages", 0, "scope")
      route = RubyVow::DependencyClosure.check(report: claimed,
        manifest: { "schema" => 1, "artifact_kind" => "release_source", "synthetic_fixture" => false },
        repository_root: root)
      assert_equal "REJECTED", route.fetch(:status)
      assert_equal "REPORT_FIELDS_MISSING", route.fetch(:errors).first.fetch(:code)
    end
  end

  def test_built_and_installed_gem_runs_specs_install_list_and_audit
    with_installed_rubyvow do |invoke, _gem_root|
      Dir.mktmpdir("rubyvow-t37-installed") do |root|
        manifest = package(root)
        store = File.join(root, "store")
        [["install", manifest], ["list"], ["audit"]].each do |action, path|
          stdout, stderr, process = invoke.call("specs", action, *([path].compact), "--store", store, "--format", "json")
          assert process.success?, "#{action}: #{stderr} #{stdout}"
          assert_equal "TESTED", JSON.parse(stdout).fetch("status")
        end
      end
    end
  end

  private

  def package(root)
    files = {
      "rbs" => ["example.rbs", "class Example\n  def call: () -> Integer\nend\n"],
      "contracts" => ["contracts.json", JSON.generate([{ "target" => "Example#call", "ensures" => "result >= 0" }])],
      "effects" => ["effects.json", JSON.generate({ "Example#call" => { "reads" => [], "writes" => [], "fails" => [] } })]
    }
    package_file = File.join(root, "lib", "example.rb")
    FileUtils.mkdir_p(File.dirname(package_file))
    File.write(package_file, "module Example; end\n")
    specification = Gem::Specification.new do |gem|
      gem.name = "example"
      gem.version = "1.2.3"
      gem.summary = "RubyVow fixture package"
      gem.authors = ["test"]
      gem.files = ["lib/example.rb"]
    end
    gem_path = File.join(root, Dir.chdir(root) { Gem::Package.build(specification, true) })
    records = { "artifact" => { "path" => File.basename(gem_path), "sha256" => Digest::SHA256.file(gem_path).hexdigest } }
    records.merge!(files.to_h do |kind, (name, contents)|
      path = File.join(root, name)
      File.write(path, contents)
      [kind, { "path" => name, "sha256" => Digest::SHA256.file(path).hexdigest }]
    end)
    manifest = { "schema" => 1, "family" => "fixture", "gem" => { "name" => "example", "version" => "1.2.3", "platform" => "ruby", "version_range" => ">= 1.0, < 2.0" },
      "artifact" => records.fetch("artifact"), "rbs" => records.fetch("rbs"),
      "contracts" => records.fetch("contracts"), "effects" => records.fetch("effects"),
      "dependencies" => [],
      "provenance" => { "source" => "local fixture", "declared_by" => "test" },
      "verification_scope" => ["contract metadata integrity"] }
    path = File.join(root, "package.json")
    File.write(path, JSON.pretty_generate(manifest))
    path
  end

  def real_family_manifest(artifact_dir, family, output_root)
    artifact = File.join(artifact_dir, family.fetch("artifact"))
    raise "real artifact digest changed: #{family.fetch('family')}" unless Digest::SHA256.file(artifact).hexdigest == family.fetch("sha256")
    spec = Gem::Package.new(artifact).spec
    deps = spec.runtime_dependencies.map do |dependency|
      { "name" => dependency.name, "requirement" => dependency.requirement.to_s, "type" => dependency.type.to_s }
    end.sort_by { |dependency| [dependency.fetch("name"), dependency.fetch("requirement")] }
    raise "fixture dependency lock differs: #{family.fetch('family')}" unless deps == family.fetch("dependencies")
    raise "fixture artifact identity differs: #{family.fetch('family')}" unless spec.name == family.fetch("name") && spec.version.to_s == family.fetch("version") && spec.platform.to_s == family.fetch("platform")
    artifact_copy = File.join(output_root, family.fetch("artifact"))
    FileUtils.cp(artifact, artifact_copy)
    records = { "artifact" => { "path" => family.fetch("artifact"), "sha256" => family.fetch("sha256") } }
    {
      "rbs" => ["#{family.fetch('name')}.rbs", "class #{family.fetch('name').capitalize}\n  def call: () -> untyped\nend\n"],
      "contracts" => ["contracts.json", JSON.generate([{ "target" => "#{family.fetch('name')}#call", "status" => "unverified", "ensures" => "true" }])],
      "effects" => ["effects.json", JSON.generate({ "#{family.fetch('name')}#call" => { "reads" => [], "writes" => [], "fails" => [] } })]
    }.each do |kind, (name, contents)|
      path = File.join(output_root, "#{family.fetch('family')}-#{name}")
      File.write(path, contents)
      records[kind] = { "path" => File.basename(path), "sha256" => Digest::SHA256.file(path).hexdigest }
    end
    manifest = {
      "schema" => 1, "family" => family.fetch("family"),
      "gem" => { "name" => family.fetch("name"), "version" => family.fetch("version"), "platform" => family.fetch("platform"), "version_range" => "= #{family.fetch('version')}" },
      "artifact" => records.fetch("artifact"), "rbs" => records.fetch("rbs"),
      "contracts" => records.fetch("contracts"), "effects" => records.fetch("effects"),
      "dependencies" => family.fetch("dependencies"),
      "provenance" => { "source" => "pinned real gem artifact", "declared_by" => "T37 fixture lock" },
      "verification_scope" => ["artifact hash and gem metadata", "direct runtime dependency declarations", "contract sidecar integrity"]
    }
    path = File.join(output_root, "#{family.fetch('family')}.json")
    File.write(path, JSON.pretty_generate(manifest))
    path
  end

  def t37_artifact_dir
    configured = ENV["RUBYVOW_T37_ARTIFACT_DIR"]
    path = configured && !configured.empty? ? configured : File.expand_path("../../work/rubyvow-t37-artifacts", __dir__)
    raise "T37 artifacts unavailable; run tools/bootstrap_t37_gems.ps1 or set RUBYVOW_T37_ARTIFACT_DIR" unless File.directory?(path)
    path
  end
end
