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
    manifest = { "schema" => 1, "gem" => { "name" => "example", "version" => "1.2.3", "version_range" => ">= 1.0, < 2.0" },
      "artifact" => records.fetch("artifact"), "rbs" => records.fetch("rbs"),
      "contracts" => records.fetch("contracts"), "effects" => records.fetch("effects"),
      "provenance" => { "source" => "local fixture", "declared_by" => "test" },
      "verification_scope" => ["contract metadata integrity"] }
    path = File.join(root, "package.json")
    File.write(path, JSON.pretty_generate(manifest))
    path
  end
end
