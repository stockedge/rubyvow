# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "tmpdir"
require "stringio"
require "fileutils"
require "open3"
require "rbconfig"
require_relative "../../lib/rubyvow"
require_relative "../../lib/rubyvow/runtime/boundary"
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

  def test_store_lock_rejects_manifest_edits_even_when_payload_digest_is_recomputed
    Dir.mktmpdir("rubyvow-t37-manifest-lock") do |root|
      source = package(root)
      store = File.join(root, "store")
      installed = RubyVow::SpecPackages.install(source, store: store)
      assert_equal "TESTED", installed.fetch("status")
      manifest_path = File.join(installed.fetch("package_path"), "package.json")
      manifest = JSON.parse(File.read(manifest_path))
      manifest.dig("provenance")["source"] = "substituted after install"
      manifest.dig("gem")["version_range"] = ">= 1.2.3, < 2.0"
      manifest["verification_scope"] = ["expanded scope"]
      contracts_path = File.join(installed.fetch("package_path"), manifest.dig("contracts", "path"))
      contracts = JSON.parse(File.read(contracts_path))
      contracts.first["target"] = "Example#changed"
      File.write(contracts_path, JSON.generate(contracts))
      manifest.dig("contracts")["sha256"] = Digest::SHA256.file(contracts_path).hexdigest
      File.write(manifest_path, JSON.pretty_generate(manifest))

      assert_equal "ERROR", RubyVow::SpecPackages.audit(store: store).fetch("status")
      listed = RubyVow::SpecPackages.list(store: store)
      assert_equal "ERROR", listed.fetch("status")
      route = RubyVow::SpecPackages.contract_route(store: store, package_id: "example-1.2.3", target: "Example#call")
      assert_equal "UNKNOWN", route.fetch("status")
      assert_equal "PACKAGE_ROUTE_INVALID", route.dig("reason_codes", 0)
    end
  end

  def test_store_identity_must_match_directory_manifest_and_route_argument
    Dir.mktmpdir("rubyvow-t37-package-identity") do |root|
      source = package(root)
      store = File.join(root, "store")
      installed = RubyVow::SpecPackages.install(source, store: store)
      assert_equal "TESTED", installed.fetch("status")
      package_dir = installed.fetch("package_path")
      manifest_path = File.join(package_dir, "package.json")
      manifest = JSON.parse(File.read(manifest_path))
      manifest["package_id"] = "other-1.2.3"
      File.write(manifest_path, JSON.pretty_generate(manifest))
      assert_equal "ERROR", RubyVow::SpecPackages.audit(store: store).fetch("status")
      route = RubyVow::SpecPackages.contract_route(store: store, package_id: "example-1.2.3", target: "Example#call")
      assert_equal "UNKNOWN", route.fetch("status")
      assert_equal "PACKAGE_ROUTE_INVALID", route.dig("reason_codes", 0)
    end
  end

  def test_generic_monitor_routes_share_strict_rbs_contract_and_effect_validation
    cases = {
      "duplicate target" => ->(contracts, _effects) { contracts.fetch("routes") << contracts.fetch("routes").first.dup },
      "version suffix spoof" => ->(contracts, _effects) { contracts.fetch("routes").first["external_spec"] = "example@1.2.3.attacker" },
      "missing effects" => ->(_contracts, effects) { effects.clear },
      "incompatible return" => ->(contracts, _effects) { contracts.dig("routes", 0, "dynamic_monitor")["return_type"] = "String" },
      "routes schema missing" => ->(contracts, _effects) { contracts.delete("schema") },
      "empty routes" => ->(contracts, _effects) { contracts["routes"].clear },
      "unmatched RBS end" => ->(_contracts, _effects) {},
      "unclosed RBS scope" => ->(_contracts, _effects) {}
    }
    cases.each do |label, mutation|
      Dir.mktmpdir("rubyvow-t37-generic-route") do |root|
        source = generic_routed_package(root)
        manifest = JSON.parse(File.read(source))
        contracts_path = File.join(root, manifest.dig("contracts", "path"))
        effects_path = File.join(root, manifest.dig("effects", "path"))
        contracts = JSON.parse(File.read(contracts_path))
        effects = JSON.parse(File.read(effects_path))
        mutation.call(contracts, effects)
        if label == "unmatched RBS end"
          rbs_path = File.join(root, manifest.dig("rbs", "path"))
          File.write(rbs_path, File.read(rbs_path) + "end\n")
          manifest.dig("rbs")["sha256"] = Digest::SHA256.file(rbs_path).hexdigest
        elsif label == "unclosed RBS scope"
          rbs_path = File.join(root, manifest.dig("rbs", "path"))
          File.write(rbs_path, File.read(rbs_path).sub(/end\s*\z/, ""))
          manifest.dig("rbs")["sha256"] = Digest::SHA256.file(rbs_path).hexdigest
        end
        File.write(contracts_path, JSON.generate(contracts))
        File.write(effects_path, JSON.generate(effects))
        manifest.dig("contracts")["sha256"] = Digest::SHA256.file(contracts_path).hexdigest
        manifest.dig("effects")["sha256"] = Digest::SHA256.file(effects_path).hexdigest
        File.write(source, JSON.pretty_generate(manifest))
        result = RubyVow::SpecPackages.install(source, store: File.join(root, "store"))
        assert_equal "ERROR", result.fetch("status"), label
      end
    end
  end

  def test_generic_route_rejects_non_gem_artifact_even_with_rehashed_manifest
    Dir.mktmpdir("rubyvow-t37-generic-artifact-kind") do |root|
      source = generic_routed_package(root)
      manifest = JSON.parse(File.read(source))
      artifact_path = File.join(root, manifest.dig("artifact", "path"))
      renamed_path = artifact_path.sub(/\.gem\z/, ".bin")
      FileUtils.mv(artifact_path, renamed_path)
      manifest.dig("artifact")["path"] = File.basename(renamed_path)
      manifest.dig("artifact")["sha256"] = Digest::SHA256.file(renamed_path).hexdigest
      File.write(source, JSON.pretty_generate(manifest))
      result = RubyVow::SpecPackages.install(source, store: File.join(root, "store"))
      assert_equal "ERROR", result.fetch("status")
    end
  end

  def test_generic_routed_gem_exposes_monitor_without_trust_or_proof
    Dir.mktmpdir("rubyvow-t37-generic-route-valid") do |root|
      source = generic_routed_package(root)
      store = File.join(root, "store")
      installed = RubyVow::SpecPackages.install(source, store: store)
      assert_equal "TESTED", installed.fetch("status")
      route = RubyVow::SpecPackages.contract_route(store: store, package_id: "example-1.2.3", target: "Example#call")
      assert_equal "DYNAMIC_MONITOR_ONLY", route.fetch("status")
      refute route.dig("trusted_contract", "trusted")
      assert_equal "UNKNOWN", route.dig("individual_proof", "status")
      manifest = JSON.parse(File.read(File.join(installed.fetch("package_path"), "package.json")))
      binding = route.fetch("package_binding")
      assert_equal Digest::SHA256.hexdigest(RubyVow::SpecPackages.canonical_manifest(manifest)), binding.fetch("manifest_sha256")
      assert_equal %w[artifact contracts effects rbs].to_h { |field| [field, manifest.dig(field, "sha256")] }, binding.fetch("files_sha256")
      route_doc = JSON.parse(File.read(File.join(installed.fetch("package_path"), manifest.dig("contracts", "path"))))
      locked_route = route_doc.fetch("routes").first
      assert_equal Digest::SHA256.hexdigest(RubyVow::SpecPackages.canonical_manifest(locked_route)), binding.fetch("route_sha256")
      assert_equal Digest::SHA256.hexdigest(RubyVow::SpecPackages.canonical_manifest(locked_route.fetch("dynamic_monitor"))), binding.fetch("dynamic_monitor_sha256")
      assert_equal manifest.fetch("provenance"), binding.fetch("provenance")
    end
  end

  def test_contract_route_rechecks_exact_locked_payload_bytes_after_manifest_validation
    Dir.mktmpdir("rubyvow-t37-route-race") do |root|
      source = generic_routed_package(root)
      store = File.join(root, "store")
      installed = RubyVow::SpecPackages.install(source, store: store)
      package_dir = installed.fetch("package_path")
      original_read = RubyVow::SpecPackages.method(:read_stored_package)
      mutated = false
      RubyVow::SpecPackages.define_singleton_method(:read_stored_package) do |directory, package_id|
        manifest = original_read.call(directory, package_id)
        unless mutated
          contracts_path = File.join(directory, manifest.dig("contracts", "path"))
          contracts = JSON.parse(File.read(contracts_path))
          contracts.dig("routes", 0, "dynamic_monitor", "ensures")[0] = "result <= 0"
          File.write(contracts_path, JSON.generate(contracts))
          mutated = true
        end
        manifest
      end
      route = RubyVow::SpecPackages.contract_route(store: store, package_id: "example-1.2.3", target: "Example#call")
      assert_equal true, mutated
      assert_equal "UNKNOWN", route.fetch("status")
      assert_includes route.fetch("reason_codes"), "PACKAGE_ROUTE_INVALID"
      assert_match(/payload changed after package validation/, route.fetch("message"))
      assert File.directory?(package_dir)
    ensure
      RubyVow::SpecPackages.define_singleton_method(:read_stored_package, original_read) if original_read
    end
  end

  def test_generic_route_requires_unique_rbs_parameter_names_and_supported_types
    Dir.mktmpdir("rubyvow-t37-generic-param") do |root|
      source = generic_routed_package(root)
      manifest = JSON.parse(File.read(source))
      contracts_path = File.join(root, manifest.dig("contracts", "path"))
      contracts = JSON.parse(File.read(contracts_path))
      contracts.dig("routes", 0, "dynamic_monitor")["parameters"] = { "x" => "Integer" }
      rbs_path = File.join(root, manifest.dig("rbs", "path"))
      rbs = File.read(rbs_path).sub("def call: () -> Integer", "def call: (x: String, x: Integer) -> Integer")
      File.write(rbs_path, rbs)
      File.write(contracts_path, JSON.generate(contracts))
      manifest.dig("rbs")["sha256"] = Digest::SHA256.file(rbs_path).hexdigest
      manifest.dig("contracts")["sha256"] = Digest::SHA256.file(contracts_path).hexdigest
      File.write(source, JSON.pretty_generate(manifest))
      result = RubyVow::SpecPackages.install(source, store: File.join(root, "store"))
      assert_equal "ERROR", result.fetch("status")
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

  def test_every_real_family_rejects_version_digest_missing_contract_and_trust_mutations
    fixture_root = File.expand_path("../fixtures/spec_packages", __dir__)
    artifact_dir = t37_artifact_dir
    families = JSON.parse(File.read(File.join(fixture_root, "real_families.json"))).fetch("families")
    families.each do |family|
      %w[version digest contract trusted approved].each do |mutation_name|
        Dir.mktmpdir("rubyvow-t37-#{family.fetch('family')}-#{mutation_name}") do |root|
          source = real_family_manifest(artifact_dir, family, root)
          manifest = JSON.parse(File.read(source))
          case mutation_name
          when "version"
            manifest.dig("gem")["version"] = "99.0.0"
            manifest.dig("gem")["version_range"] = "= 99.0.0"
          when "digest"
            manifest.dig("artifact")["sha256"] = "0" * 64
          when "contract"
            contract_path = File.join(root, manifest.dig("contracts", "path"))
            contracts = JSON.parse(File.read(contract_path))
            contracts["routes"] = []
            File.write(contract_path, JSON.generate(contracts))
            manifest.dig("contracts")["sha256"] = Digest::SHA256.file(contract_path).hexdigest
          when "trusted", "approved"
            manifest[mutation_name] = true
          end
          changed = File.join(root, "#{mutation_name}.json")
          File.write(changed, JSON.pretty_generate(manifest))
          result = RubyVow::SpecPackages.install(changed, store: File.join(root, "store"))
          assert_equal "ERROR", result.fetch("status"), "#{family.fetch('family')} #{mutation_name}: #{result.inspect}"
        end
      end

      Dir.mktmpdir("rubyvow-t37-#{family.fetch('family')}-audit") do |root|
        source = real_family_manifest(artifact_dir, family, root)
        store = File.join(root, "store")
        installed = RubyVow::SpecPackages.install(source, store: store)
        assert_equal "TESTED", installed.fetch("status"), family.fetch("family")
        artifact = Dir[File.join(installed.fetch("package_path"), "payload", "artifact-*")].fetch(0)
        File.binwrite(artifact, File.binread(artifact) + "\0tamper")
        audit = RubyVow::SpecPackages.audit(store: store)
        assert_equal "ERROR", audit.fetch("status"), family.fetch("family")
        assert_includes audit.dig("packages", 0, "reason_codes"), "PACKAGE_INTEGRITY_FAILED"
      end
    end
  end

  def test_real_family_install_rejects_omitted_and_incompatible_contract_metadata
    fixture_root = File.expand_path("../fixtures/spec_packages", __dir__)
    family = JSON.parse(File.read(File.join(fixture_root, "real_families.json"))).fetch("families").find do |entry|
      entry.fetch("family") == "job"
    end
    Dir.mktmpdir("rubyvow-t37-contract-compatibility") do |root|
      source = real_family_manifest(t37_artifact_dir, family, root)
      manifest = JSON.parse(File.read(source))
      contract_path = File.join(root, manifest.dig("contracts", "path"))
      contracts = JSON.parse(File.read(contract_path))
      contracts["routes"] = []
      File.write(contract_path, JSON.generate(contracts))
      manifest.dig("contracts")["sha256"] = Digest::SHA256.file(contract_path).hexdigest
      omitted = File.join(root, "omitted.json")
      File.write(omitted, JSON.pretty_generate(manifest))
      assert_equal "ERROR", RubyVow::SpecPackages.install(omitted, store: File.join(root, "store")).fetch("status")

      source = real_family_manifest(t37_artifact_dir, family, root)
      manifest = JSON.parse(File.read(source))
      contract_path = File.join(root, manifest.dig("contracts", "path"))
      contracts = JSON.parse(File.read(contract_path))
      contracts.dig("routes", 0, "dynamic_monitor")["return_type"] = "String"
      File.write(contract_path, JSON.generate(contracts))
      manifest.dig("contracts")["sha256"] = Digest::SHA256.file(contract_path).hexdigest
      incompatible = File.join(root, "incompatible.json")
      File.write(incompatible, JSON.pretty_generate(manifest))
      assert_equal "ERROR", RubyVow::SpecPackages.install(incompatible, store: File.join(root, "bad-store")).fetch("status")

      manifest = JSON.parse(File.read(source))
      manifest["family"] = "authorization"
      wrong_family = File.join(root, "wrong-family.json")
      File.write(wrong_family, JSON.pretty_generate(manifest))
      assert_equal "ERROR", RubyVow::SpecPackages.install(wrong_family, store: File.join(root, "family-store")).fetch("status")

      source = real_family_manifest(t37_artifact_dir, family, root)
      manifest = JSON.parse(File.read(source))
      effects_path = File.join(root, manifest.dig("effects", "path"))
      File.write(effects_path, JSON.generate({}))
      manifest.dig("effects")["sha256"] = Digest::SHA256.file(effects_path).hexdigest
      omitted_effect = File.join(root, "omitted-effect.json")
      File.write(omitted_effect, JSON.pretty_generate(manifest))
      assert_equal "ERROR", RubyVow::SpecPackages.install(omitted_effect, store: File.join(root, "effect-store")).fetch("status")
    end
  end

  def test_audit_rechecks_contract_compatibility_after_hashes_are_recomputed
    fixture_root = File.expand_path("../fixtures/spec_packages", __dir__)
    family = JSON.parse(File.read(File.join(fixture_root, "real_families.json"))).fetch("families").find do |entry|
      entry.fetch("family") == "native_extension"
    end
    Dir.mktmpdir("rubyvow-t37-audit-contract") do |root|
      source = real_family_manifest(t37_artifact_dir, family, root)
      store = File.join(root, "store")
      installed = RubyVow::SpecPackages.install(source, store: store)
      assert_equal "TESTED", installed.fetch("status")
      package_path = installed.fetch("package_path")
      manifest_path = File.join(package_path, "package.json")
      manifest = JSON.parse(File.read(manifest_path))
      contract_path = File.join(package_path, manifest.dig("contracts", "path"))
      contracts = JSON.parse(File.read(contract_path))
      contracts.dig("routes", 0)["target"] = "PG.missing_method"
      File.write(contract_path, JSON.generate(contracts))
      manifest.dig("contracts")["sha256"] = Digest::SHA256.file(contract_path).hexdigest
      File.write(manifest_path, JSON.pretty_generate(manifest))

      audit = RubyVow::SpecPackages.audit(store: store)
      assert_equal "ERROR", audit.fetch("status")
      assert_includes audit.dig("packages", 0, "reason_codes"), "PACKAGE_INTEGRITY_FAILED"
      refute audit.fetch("trusted")
    end
  end

  def test_contract_route_rejects_an_external_spec_version_substitution
    fixture_root = File.expand_path("../fixtures/spec_packages", __dir__)
    fixture = JSON.parse(File.read(File.join(fixture_root, "real_families.json")))
    family = fixture.fetch("families").find { |entry| entry.fetch("family") == "authorization" }
    Dir.mktmpdir("rubyvow-t37-external-spec") do |root|
      source = real_family_manifest(t37_artifact_dir, family, root)
      manifest = JSON.parse(File.read(source))
      contract_path = File.join(root, manifest.dig("contracts", "path"))
      contracts = JSON.parse(File.read(contract_path))
      contracts.fetch("routes").first["external_spec"] = "pundit@9.0.0"
      File.write(contract_path, JSON.generate(contracts))
      manifest.dig("contracts")["sha256"] = Digest::SHA256.file(contract_path).hexdigest
      File.write(source, JSON.pretty_generate(manifest))
      store = File.join(root, "store")
      installed = RubyVow::SpecPackages.install(source, store: store)
      assert_equal "ERROR", installed.fetch("status")
      route = RubyVow::SpecPackages.contract_route(store: store, package_id: "pundit-2.5.2", target: family.fetch("contract_target"))
      assert_equal "UNKNOWN", route.fetch("status")
      assert_equal "PACKAGE_NOT_INSTALLED", route.dig("reason_codes", 0)

      source = real_family_manifest(t37_artifact_dir, family, root)
      manifest = JSON.parse(File.read(source))
      rbs_path = File.join(root, manifest.dig("rbs", "path"))
      File.write(rbs_path, File.read(rbs_path).sub("def pundit_user:", "def missing_method:"))
      manifest.dig("rbs")["sha256"] = Digest::SHA256.file(rbs_path).hexdigest
      File.write(source, JSON.pretty_generate(manifest))
      second_store = File.join(root, "missing-rbs-store")
      installed = RubyVow::SpecPackages.install(source, store: second_store)
      assert_equal "ERROR", installed.fetch("status")
      missing_rbs = RubyVow::SpecPackages.contract_route(store: second_store, package_id: "pundit-2.5.2", target: family.fetch("contract_target"))
      assert_equal "PACKAGE_NOT_INSTALLED", missing_rbs.dig("reason_codes", 0)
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

  def test_installed_gem_routes_all_real_families_to_monitor_without_trust_or_proof
    fixture_root = File.expand_path("../fixtures/spec_packages", __dir__)
    fixture = JSON.parse(File.read(File.join(fixture_root, "real_families.json")))
    artifact_dir = t37_artifact_dir
    with_installed_rubyvow do |_invoke, gem_root|
      Dir.mktmpdir("rubyvow-t37-installed-real") do |root|
        runtime_libs = t37_runtime_libs(artifact_dir)
        gem_home = t37_gem_home
        store = File.join(root, "store")
        package_inputs = fixture.fetch("families").map do |family|
          { "family" => family.fetch("family"), "manifest" => real_family_manifest(artifact_dir, family, root),
            "package_id" => "#{family.fetch('name')}-#{family.fetch('version')}", "target" => family.fetch("contract_target") }
        end
        script = <<~'RUBY'
          require "json"
          require "stringio"
          require "rubyvow"
          require "rubyvow/spec_packages"
          require "rubyvow/runtime/boundary"
          store, raw_inputs, raw_runtime_libs = ARGV
          inputs = JSON.parse(raw_inputs)
          runtime_libs = JSON.parse(raw_runtime_libs)
          command_results = inputs.map do |item|
            captured = StringIO.new
            previous = $stdout
            begin
              $stdout = captured
              code = RubyVow::CLI.run(["specs", "install", item.fetch("manifest"), "--store", store, "--format", "json"])
            ensure
              $stdout = previous
            end
            { "family" => item.fetch("family"), "exit_code" => code, "result" => JSON.parse(captured.string) }
          end
          run = ->(args) do
            captured = StringIO.new
            previous = $stdout
            begin
              $stdout = captured
              code = RubyVow::CLI.run(args)
            ensure
              $stdout = previous
            end
            [code, JSON.parse(captured.string)]
          end
          list_code, list = run.call(["specs", "list", "--store", store, "--format", "json"])
          audit_code, audit = run.call(["specs", "audit", "--store", store, "--format", "json"])
          routes = inputs.map do |item|
            route = RubyVow::SpecPackages.contract_route(store: store, package_id: item.fetch("package_id"), target: item.fetch("target"))
            monitor_data = route.fetch("dynamic_monitoring")
            monitor = RubyVow::Runtime::BoundaryMonitor.new(name: item.fetch("target"),
              parameters: monitor_data.fetch("parameters"), requires: monitor_data.fetch("requires"), ensures: monitor_data.fetch("ensures"))
            if item.fetch("family") == "active_record"
              require "active_model"
              require "active_record/version"
              require "active_record/type/text"
            end
            require "pundit" if item.fetch("family") == "authorization"
            if item.fetch("family") == "job"
              require "sidekiq"
              require "sidekiq/capsule"
            end
            require "pg" if item.fetch("family") == "native_extension"
            actual = case item.fetch("family")
                     when "active_record"
                       ActiveRecord::Type::Text.new.type
                     when "authorization"
                       controller = Class.new do
                         include Pundit::Authorization
                         def current_user = (@current_user ||= Object.new)
                       end
                       controller.new.send(:pundit_user)
                     when "job"
                       Sidekiq::Config.new.concurrency
                     when "native_extension"
                       PG.library_version
                     end
            accepted = monitor.call({}) { actual }
            rejected = begin
              invalid = item.fetch("family") == "authorization" ? nil :
                (item.fetch("family") == "active_record" ? nil : -1)
              monitor.call({}) { invalid }
              false
            rescue RubyVow::Runtime::PostconditionViolation
              true
            end
            missing = RubyVow::SpecPackages.contract_route(store: store, package_id: item.fetch("package_id"), target: "missing.external.Target#call")
            { "family" => item.fetch("family"), "route" => route, "monitor_accepted" => accepted,
              "actual_result" => (actual == true || actual == false || actual.is_a?(Numeric) ? actual : (actual.is_a?(Symbol) ? "symbol" : "object")),
              "monitor_rejected_bad_result" => rejected, "missing" => missing }
          end
          versions = { "active_record" => ActiveRecord::VERSION::STRING, "pundit" => Pundit::VERSION.to_s,
            "sidekiq" => Sidekiq::VERSION, "pg" => PG::VERSION }
          sources = {
            "active_record" => $LOADED_FEATURES.find { |feature| feature.end_with?("active_record/type/text.rb") },
            "pundit" => Pundit::Authorization.instance_method(:pundit_user).source_location.first,
            "sidekiq" => Sidekiq::Config.instance_method(:concurrency).source_location.first,
            "pg" => $LOADED_FEATURES.find { |feature| feature.match?(/pg_ext\.(?:so|dll|bundle)\z/) }
          }
          puts JSON.generate("commands" => command_results, "list_exit_code" => list_code, "list" => list,
            "loaded_versions" => versions,
            "loaded_sources" => sources, "runtime_libs" => runtime_libs, "gem_home" => ENV.fetch("GEM_HOME"),
            "gem_paths" => Gem.path,
            "audit_exit_code" => audit_code, "audit" => audit, "routes" => routes)
        RUBY
        command = [RbConfig.ruby, *runtime_libs.flat_map { |path| ["-I", path] }, "-I", File.join(gem_root, "lib"), "-e", script,
          store, JSON.generate(package_inputs), JSON.generate(runtime_libs)]
        output, error, process = Open3.capture3({ "GEM_HOME" => gem_home, "GEM_PATH" => gem_home }, *command)
        assert process.success?, "installed package CLI failed: #{error} #{output}"
        evidence = JSON.parse(output)
        assert_equal({ "active_record" => "8.0.5.2", "pundit" => "2.5.2", "sidekiq" => "8.1.8", "pg" => "1.6.2" }, evidence.fetch("loaded_versions"))
        assert_equal [evidence.fetch("gem_home").tr("\\", "/")], evidence.fetch("gem_paths").map { |path| path.tr("\\", "/") }
        sources = evidence.fetch("loaded_sources")
        %w[active_record pundit sidekiq pg].each do |family|
          assert sources.fetch(family), "#{family} source path was not loaded"
          artifact_hint = { "active_record" => "activerecord", "pundit" => "pundit", "sidekiq" => "sidekiq", "pg" => "pg-" }.fetch(family)
          runtime_lib = evidence.fetch("runtime_libs").find { |path| path.include?(artifact_hint) }
          source_root = File.dirname(runtime_lib).tr("\\", "/")
          assert sources.fetch(family).tr("\\", "/").start_with?(source_root), "#{family}: #{sources.fetch(family)} not under #{source_root}"
        end
        assert evidence.fetch("commands").all? { |item| item.fetch("exit_code").zero? && item.dig("result", "status") == "TESTED" }
        assert_equal 0, evidence.fetch("list_exit_code")
        assert_equal 4, evidence.dig("list", "packages").length
        evidence.dig("list", "packages").each do |listed|
          assert_equal %w[artifact contracts effects rbs], listed.fetch("files").keys.sort
          assert listed.fetch("files").values.all? { |file| file.fetch("sha256").match?(/\A[0-9a-f]{64}\z/) }
          refute_empty listed.fetch("provenance")
          refute_empty listed.fetch("verification_scope")
        end
        assert_equal 0, evidence.fetch("audit_exit_code")
        assert_equal "TESTED", evidence.dig("audit", "status")
        assert_equal 4, evidence.dig("audit", "packages").length
        evidence.fetch("routes").each do |item|
          family = fixture.fetch("families").find { |entry| entry.fetch("family") == item.fetch("family") }
          route = item.fetch("route")
          assert_equal "DYNAMIC_MONITOR_ONLY", route.fetch("status"), family.fetch("family")
          assert_equal family.fetch("contract_target"), route.fetch("target")
          assert route.dig("dynamic_monitoring", "available")
          refute route.dig("trusted_contract", "trusted")
          assert_equal "UNKNOWN", route.dig("individual_proof", "status")
          assert item.fetch("monitor_accepted")
          assert item.fetch("monitor_rejected_bad_result")
          case item.fetch("family")
          when "active_record" then assert_equal "symbol", item.fetch("actual_result")
          when "authorization" then assert_equal "object", item.fetch("actual_result")
          when "job", "native_extension" then assert_operator item.fetch("actual_result"), :>=, 1
          end
          assert_equal "EXTERNAL_SPEC_MISSING", item.dig("missing", "reason_codes", 0)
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

  def generic_routed_package(root)
    source = package(root)
    manifest = JSON.parse(File.read(source))
    external_spec = "example@1.2.3"
    target = "Example#call"
    rbs_path = File.join(root, manifest.dig("rbs", "path"))
    contracts_path = File.join(root, manifest.dig("contracts", "path"))
    effects_path = File.join(root, manifest.dig("effects", "path"))
    File.write(rbs_path, "# @rubyvow-external-spec #{external_spec}\n# @rubyvow-target #{target}\nclass Example\n  def call: () -> Integer\nend\n")
    File.write(contracts_path, JSON.generate({ "schema" => 1, "routes" => [{
      "target" => target, "external_spec" => external_spec, "rbs_signature" => "def call:",
      "dynamic_monitor" => { "parameters" => {}, "return_type" => "Integer", "requires" => ["true"], "ensures" => ["result >= 0"] }
    }] }))
    File.write(effects_path, JSON.generate({ target => { "reads" => [], "writes" => [], "fails" => [] } }))
    %w[rbs contracts effects].each do |field|
      manifest.dig(field)["sha256"] = Digest::SHA256.file(File.join(root, manifest.dig(field, "path"))).hexdigest
    end
    File.write(source, JSON.pretty_generate(manifest))
    source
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
    target = family.fetch("contract_target")
    external_spec = "#{family.fetch('name')}@#{family.fetch('version')}"
    rbs_class, method, return_type, kind = case family.fetch("family")
                                    when "active_record" then ["ActiveRecord::Type::Text", "type", "untyped", "class"]
                                    when "authorization" then ["Pundit::Authorization", "pundit_user", "untyped", "module"]
                                    when "job" then ["Sidekiq::Config", "concurrency", "Integer", "class"]
                                    when "native_extension" then ["PG", "library_version", "Integer", "module"]
                                    else raise "unknown real dependency family #{family.fetch('family')}"
                                    end
    rbs_namespace = rbs_class.split("::")
    rbs_signature = target.include?(".") ? "def self.#{method}:" : "def #{method}:"
    rbs_text = "# @rubyvow-external-spec #{external_spec}\n# @rubyvow-target #{target}\n" +
      rbs_namespace.each_with_index.map { |name, index| "#{'  ' * index}#{index == rbs_namespace.length - 1 ? kind : 'module'} #{name}\n" }.join +
      "#{'  ' * rbs_namespace.length}#{rbs_signature} () -> #{return_type}\n" +
      rbs_namespace.each_index.to_a.reverse.map { |index| "#{'  ' * index}end\n" }.join
    {
      "rbs" => ["#{family.fetch('name')}.rbs", rbs_text],
      "contracts" => ["contracts.json", JSON.generate({ "schema" => 1, "routes" => [{
        "id" => "#{family.fetch('family')}.contract.v1", "target" => target, "external_spec" => external_spec,
        "rbs_signature" => rbs_signature,
        "dynamic_monitor" => { "parameters" => {}, "return_type" => return_type, "requires" => ["true"], "ensures" => [
          family.fetch("family") == "authorization" ? "result != nil" :
            (family.fetch("family") == "active_record" ? "result != nil" : "result >= 1")
        ] },
        "trusted_contract" => false, "individual_proof" => { "status" => "UNVERIFIED" }
      }] })],
      "effects" => ["effects.json", JSON.generate({ target => { "reads" => [], "writes" => [], "fails" => [] } })]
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
      "provenance" => { "artifact_source" => "https://rubygems.org/downloads/#{family.fetch('artifact')}",
        "rbs_contract_source" => "T37-authored route fixture for #{target}",
        "declared_by" => "T37 fixture lock" },
      "verification_scope" => ["artifact hash and gem metadata", "direct runtime dependency declarations", "RBS-backed dynamic monitor route", "contract/effect sidecar integrity"]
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

  def t37_runtime_libs(artifact_dir)
    lock_path = File.expand_path("../fixtures/spec_packages/t37_runtime_lock.json", __dir__)
    lock = JSON.parse(File.read(lock_path))
    gem_home = t37_gem_home
    lock.fetch("packages").each do |package|
      artifact = File.join(artifact_dir, package.fetch("artifact"))
      raise "T37 artifact unavailable: #{package.fetch('artifact')}; run tools/bootstrap_t37_runtime.ps1" unless File.file?(artifact)
      raise "T37 artifact digest mismatch: #{package.fetch('artifact')}" unless Digest::SHA256.file(artifact).hexdigest == package.fetch("sha256")
      gem_spec = Gem::Package.new(artifact).spec
      assert_equal package.fetch("name"), gem_spec.name
      assert_equal package.fetch("version"), gem_spec.version.to_s
      assert_equal package.fetch("platform"), gem_spec.platform.to_s
      platform_suffix = package.fetch("platform") == "ruby" ? "" : "-#{package.fetch('platform')}"
      gem_path = File.join(gem_home, "gems", "#{package.fetch('name')}-#{package.fetch('version')}#{platform_suffix}")
      raise "T37 isolated gem missing: #{package.fetch('name')}; run tools/bootstrap_t37_runtime.ps1" unless File.directory?(gem_path)
    end
    lock.fetch("packages").map do |package|
      suffix = package.fetch("platform") == "ruby" ? "" : "-#{package.fetch('platform')}"
      File.join(gem_home, "gems", "#{package.fetch('name')}-#{package.fetch('version')}#{suffix}", "lib")
    end
  end

  def t37_gem_home
    configured = ENV["RUBYVOW_T37_GEM_HOME"]
    configured && !configured.empty? ? configured : File.expand_path("../../work/rubyvow-t37-gem-home", __dir__)
  end
end
