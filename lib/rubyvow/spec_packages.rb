# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "pathname"
require "rubygems"
require "rubygems/package"

module RubyVow
  module SpecPackages
    FILE_FIELDS = %w[artifact rbs contracts effects].freeze

    module_function

    def install(manifest_path, store: File.expand_path("../../.rubyvow/spec-packages", __dir__))
      source = File.expand_path(manifest_path)
      manifest = JSON.parse(File.read(source), allow_duplicate_key: false)
      validate_manifest!(manifest, File.dirname(source))
      name = manifest.dig("gem", "name")
      version = manifest.dig("gem", "version")
      package_id = "#{name}-#{version}"
      raise ArgumentError, "unsafe package identity" unless package_id.match?(/\A[A-Za-z0-9_.-]+\z/) && !package_id.include?("..")
      store = File.expand_path(store)
      FileUtils.mkdir_p(store)
      destination = File.join(store, package_id)
      raise ArgumentError, "package is already installed: #{package_id}" if File.exist?(destination)
      temporary = File.join(store, ".#{package_id}.tmp-#{Process.pid}-#{rand(1 << 30)}")
      FileUtils.mkdir_p(File.join(temporary, "payload"))
      normalized = deep_copy(manifest)
      FILE_FIELDS.each do |field|
        record = normalized.fetch(field)
        input = safe_child(File.dirname(source), record.fetch("path"))
        name_only = File.basename(record.fetch("path"))
        output_name = "#{field}-#{name_only}"
        FileUtils.cp(input, File.join(temporary, "payload", output_name), preserve: true)
        record["path"] = File.join("payload", output_name).tr("\\", "/")
      end
      normalized["package_id"] = package_id
      normalized["trusted"] = false
      normalized["approved"] = false
      File.write(File.join(temporary, "package.json"), JSON.pretty_generate(normalized) + "\n")
      File.rename(temporary, destination)
      { "schema" => 1, "status" => "TESTED", "operation" => "install", "package_id" => package_id,
        "trusted" => false, "package_path" => destination }
    rescue JSON::ParserError, KeyError, ArgumentError, Errno::ENOENT, Errno::EACCES => error
      FileUtils.rm_rf(temporary) if defined?(temporary) && temporary && File.directory?(temporary)
      { "schema" => 1, "status" => "ERROR", "errors" => [{ "code" => "PACKAGE_INPUT_INVALID", "message" => error.message }] }
    rescue StandardError => error
      FileUtils.rm_rf(temporary) if defined?(temporary) && temporary && File.directory?(temporary)
      { "schema" => 1, "status" => "ERROR", "errors" => [{ "code" => "PACKAGE_INSTALL_FAILED", "message" => "#{error.class}: #{error.message}" }] }
    end

    def list(store: File.expand_path("../../.rubyvow/spec-packages", __dir__))
      return { "schema" => 1, "status" => "TESTED", "packages" => [] } unless File.directory?(store)
      packages = Dir.children(store).sort.filter_map do |entry|
        path = File.join(store, entry, "package.json")
        next unless File.file?(path)
        manifest = JSON.parse(File.read(path), allow_duplicate_key: false)
        { "package_id" => manifest["package_id"], "family" => manifest["family"], "gem" => manifest["gem"],
          "version_range" => manifest.dig("gem", "version_range"), "dependencies" => manifest["dependencies"],
          "files" => FILE_FIELDS.to_h { |field| [field, manifest.fetch(field)] },
          "provenance" => manifest["provenance"],
          "trusted" => false, "verification_scope" => manifest["verification_scope"] }
      end
      { "schema" => 1, "status" => "TESTED", "packages" => packages }
    rescue JSON::ParserError, Errno::EACCES => error
      { "schema" => 1, "status" => "ERROR", "errors" => [{ "code" => "PACKAGE_LIST_INVALID", "message" => error.message }] }
    end

    def audit(store: File.expand_path("../../.rubyvow/spec-packages", __dir__))
      unless File.directory?(store)
        return { "schema" => 1, "status" => "TESTED", "packages" => [], "trusted" => false, "scope" => "integrity only" }
      end
      results = Dir.children(store).sort.filter_map do |entry|
        package_dir = File.join(store, entry)
        next unless File.directory?(package_dir)
        manifest_path = File.join(package_dir, "package.json")
        unless File.file?(manifest_path)
          next({ "package_id" => entry, "status" => "ERROR", "reason_codes" => ["PACKAGE_MANIFEST_MISSING"] })
        end
        begin
          manifest = JSON.parse(File.read(manifest_path), allow_duplicate_key: false)
          validate_manifest!(manifest, package_dir, stored: true)
          expected_id = "#{manifest.dig('gem', 'name')}-#{manifest.dig('gem', 'version')}"
          raise ArgumentError, "package identity does not match directory" unless entry == expected_id && manifest["package_id"] == expected_id
          { "package_id" => manifest.fetch("package_id"), "family" => manifest["family"],
            "status" => "TESTED", "trusted" => false,
            "verified" => false, "scope" => "file integrity and declared metadata only" }
        rescue StandardError => error
          { "package_id" => entry, "status" => "ERROR", "trusted" => false,
            "reason_codes" => ["PACKAGE_INTEGRITY_FAILED"], "message" => error.message }
        end
      end
      good = results.all? { |result| result["status"] == "TESTED" }
      { "schema" => 1, "status" => good ? "TESTED" : "ERROR", "packages" => results,
        "trusted" => false, "scope" => "integrity only; audit does not approve trust or prove contracts" }
    rescue StandardError => error
      { "schema" => 1, "status" => "ERROR", "errors" => [{ "code" => "PACKAGE_AUDIT_FAILED", "message" => error.message }] }
    end

    # Resolve a versioned external gem contract to a RBS-backed dynamic monitor
    # description. Package installation never marks the contract trusted or
    # individually proved; consumers must keep those assurance levels distinct.
    def contract_route(package_id:, target:, store: File.expand_path("../../.rubyvow/spec-packages", __dir__))
      return route_unknown("PACKAGE_ID_INVALID", "package id is required") unless package_id.is_a?(String) && package_id.match?(/\A[A-Za-z0-9_.-]+\z/) && !package_id.include?("..")
      return route_unknown("TARGET_INVALID", "contract target is required") unless target.is_a?(String) && !target.empty?
      store_root = File.expand_path(store)
      package_dir = File.join(store_root, package_id)
      manifest_path = File.join(package_dir, "package.json")
      return route_unknown("PACKAGE_NOT_INSTALLED", "spec package is not installed") unless File.file?(manifest_path)
      manifest = JSON.parse(File.read(manifest_path), allow_duplicate_key: false)
      validate_manifest!(manifest, package_dir, stored: true)
      routes_doc = JSON.parse(File.read(safe_child(package_dir, manifest.dig("contracts", "path"))), allow_duplicate_key: false)
      routes = routes_doc.is_a?(Hash) ? routes_doc["routes"] : nil
      return route_unknown("CONTRACT_ROUTE_MISSING", "contract sidecar has no routes") unless routes.is_a?(Array)
      route = routes.find { |item| item.is_a?(Hash) && item["target"] == target }
      return route_unknown("EXTERNAL_SPEC_MISSING", "no external contract route for #{target}") unless route
      expected_external = "#{manifest.dig('gem', 'name')}@#{manifest.dig('gem', 'version')}"
      rbs = File.read(safe_child(package_dir, manifest.dig("rbs", "path")))
      unless route["external_spec"] == expected_external && rbs.include?("# @rubyvow-external-spec #{expected_external}") &&
          rbs.include?("# @rubyvow-target #{target}") && route["rbs_signature"].is_a?(String) &&
          rbs.include?(route.fetch("rbs_signature"))
        return route_unknown("EXTERNAL_SPEC_MISSING", "RBS route for #{target} does not bind to #{expected_external}",
          package_id: package_id, target: target)
      end
      monitor = route["dynamic_monitor"]
      valid_monitor = monitor.is_a?(Hash) && monitor["parameters"].is_a?(Hash) &&
        monitor["requires"].is_a?(Array) && monitor["ensures"].is_a?(Array)
      return route_unknown("DYNAMIC_MONITOR_UNSUPPORTED", "route has no supported dynamic monitor clauses", package_id: package_id, target: target) unless valid_monitor
      {
        "schema" => 1, "status" => "DYNAMIC_MONITOR_ONLY", "package_id" => package_id,
        "target" => target, "external_spec" => expected_external,
        "dynamic_monitoring" => { "available" => true, "parameters" => monitor.fetch("parameters"),
          "requires" => monitor.fetch("requires"), "ensures" => monitor.fetch("ensures") },
        "trusted_contract" => { "available" => false, "trusted" => false, "approved" => false },
        "individual_proof" => { "status" => "UNKNOWN", "verified" => false,
          "reason_codes" => ["INDIVIDUAL_PROOF_NOT_ATTACHED"] }
      }
    rescue JSON::ParserError, KeyError, ArgumentError, Errno::ENOENT, Errno::EACCES => error
      route_unknown("PACKAGE_ROUTE_INVALID", error.message, package_id: package_id, target: target)
    end

    def route_unknown(code, message, package_id: nil, target: nil)
      { "schema" => 1, "status" => "UNKNOWN", "package_id" => package_id, "target" => target,
        "trusted_contract" => { "available" => false, "trusted" => false },
        "individual_proof" => { "status" => "UNKNOWN", "verified" => false },
        "reason_codes" => [code], "message" => message }
    end

    def validate_manifest!(manifest, root, stored: false)
      raise ArgumentError, "schema must be 1" unless manifest.is_a?(Hash) && manifest["schema"] == 1
      gem = manifest.fetch("gem")
      raise ArgumentError, "gem name/version/range are required" unless gem.is_a?(Hash) && %w[name version version_range].all? { |key| gem[key].is_a?(String) && !gem[key].empty? }
      version = Gem::Version.new(gem.fetch("version"))
      requirement = Gem::Requirement.new(*gem.fetch("version_range").split(",").map(&:strip))
      raise ArgumentError, "gem version is outside declared range" unless requirement.satisfied_by?(version)
      raise ArgumentError, "gem platform is required" unless gem["platform"].is_a?(String) && !gem["platform"].empty?
      dependencies = manifest.fetch("dependencies")
      raise ArgumentError, "dependencies must be a list" unless dependencies.is_a?(Array)
      normalized_dependencies = dependencies.map do |dependency|
        unless dependency.is_a?(Hash) && dependency["name"].is_a?(String) && dependency["requirement"].is_a?(String) && dependency["type"] == "runtime"
          raise ArgumentError, "runtime dependency name, requirement and type are required"
        end
        Gem::Dependency.new(dependency.fetch("name"), dependency.fetch("requirement"), :runtime)
      end.sort_by { |dependency| [dependency.name, dependency.requirement.to_s] }
      if dependencies.map { |dependency| [dependency.fetch("name"), dependency.fetch("requirement"), dependency.fetch("type")] } !=
          normalized_dependencies.map { |dependency| [dependency.name, dependency.requirement.to_s, dependency.type.to_s] }
        raise ArgumentError, "runtime dependencies must be sorted and unique"
      end
      raise ArgumentError, "trust cannot be approved by package installation" if manifest["trusted"] == true || manifest["approved"] == true
      raise ArgumentError, "verification_scope must be a nonempty string list" unless manifest["verification_scope"].is_a?(Array) && manifest["verification_scope"].all? { |item| item.is_a?(String) && !item.empty? }
      raise ArgumentError, "provenance is required" unless manifest["provenance"].is_a?(Hash) && !manifest["provenance"].empty?
      FILE_FIELDS.each do |field|
        record = manifest.fetch(field)
        raise ArgumentError, "#{field} path and sha256 are required" unless record.is_a?(Hash) && record["path"].is_a?(String) && record["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
        path = safe_child(root, record.fetch("path"))
        raise ArgumentError, "missing #{field} artifact" unless File.file?(path)
        actual = Digest::SHA256.file(path).hexdigest
        raise ArgumentError, "#{field} digest mismatch" unless actual == record.fetch("sha256")
        raise ArgumentError, "#{field} artifact is empty" if File.size(path).zero?
        if %w[contracts effects].include?(field)
          data = JSON.parse(File.read(path), allow_duplicate_key: false)
          raise ArgumentError, "#{field} declaration is empty" if data.respond_to?(:empty?) && data.empty?
        end
        if field == "artifact" && File.extname(path) == ".gem"
          spec = Gem::Package.new(path).spec
          raise ArgumentError, "gem artifact identity differs from manifest" unless spec.name == gem.fetch("name") && spec.version == version
          raise ArgumentError, "gem artifact platform differs from manifest" unless spec.platform.to_s == gem.fetch("platform")
          actual_dependencies = spec.runtime_dependencies.map do |dependency|
            { "name" => dependency.name, "requirement" => dependency.requirement.to_s, "type" => dependency.type.to_s }
          end.sort_by { |dependency| [dependency.fetch("name"), dependency.fetch("requirement")] }
          raise ArgumentError, "gem runtime dependencies differ from manifest" unless actual_dependencies == dependencies
        end
      end
      true
    end

    def safe_child(root, relative)
      raise ArgumentError, "absolute package paths are forbidden" if Pathname.new(relative).absolute?
      base = File.expand_path(root)
      candidate = File.expand_path(relative, base)
      raise ArgumentError, "package path escapes its root" unless candidate.start_with?(base + File::SEPARATOR)
      base_real = File.realpath(base)
      candidate_real = File.realpath(candidate)
      raise ArgumentError, "package symlink escapes its root" unless candidate_real.start_with?(base_real + File::SEPARATOR)
      candidate_real
    end

    def deep_copy(value)
      JSON.parse(JSON.generate(value))
    end
  end
end
