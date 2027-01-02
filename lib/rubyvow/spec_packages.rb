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
    REAL_FAMILIES = {
      "active_record" => "activerecord", "authorization" => "pundit",
      "job" => "sidekiq", "native_extension" => "pg"
    }.freeze
    FAMILY_BY_GEM = REAL_FAMILIES.invert.freeze
    REAL_FAMILY_TARGETS = {
      "active_record" => "ActiveRecord::Type::Text#type",
      "authorization" => "Pundit::Authorization#pundit_user",
      "job" => "Sidekiq::Config#concurrency",
      "native_extension" => "PG.library_version"
    }.freeze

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
      validate_manifest!(normalized, temporary, stored: true)
      write_manifest_lock(temporary, normalized)
      validate_stored_package!(temporary, package_id, normalized)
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
      packages = Dir.children(store).sort.map do |entry|
        package_dir = safe_child(store, entry)
        raise ArgumentError, "package entry is not a directory: #{entry}" unless File.directory?(package_dir)
        manifest = read_stored_package(package_dir, entry)
        { "package_id" => manifest["package_id"], "family" => manifest["family"], "gem" => manifest["gem"],
          "version_range" => manifest.dig("gem", "version_range"), "dependencies" => manifest["dependencies"],
          "files" => FILE_FIELDS.to_h { |field| [field, manifest.fetch(field)] },
          "provenance" => manifest["provenance"],
          "trusted" => false, "verification_scope" => manifest["verification_scope"] }
      end
      { "schema" => 1, "status" => "TESTED", "packages" => packages }
    rescue StandardError => error
      { "schema" => 1, "status" => "ERROR", "errors" => [{ "code" => "PACKAGE_LIST_INVALID", "message" => error.message }] }
    end

    def audit(store: File.expand_path("../../.rubyvow/spec-packages", __dir__))
      unless File.directory?(store)
        return { "schema" => 1, "status" => "TESTED", "packages" => [], "trusted" => false, "scope" => "integrity only" }
      end
      results = Dir.children(store).sort.filter_map do |entry|
        package_dir = File.join(store, entry)
        unless File.directory?(package_dir) && !File.symlink?(package_dir)
          next({ "package_id" => entry, "status" => "ERROR", "reason_codes" => ["PACKAGE_DIRECTORY_INVALID"] })
        end
        manifest_path = File.join(package_dir, "package.json")
        unless File.file?(manifest_path)
          next({ "package_id" => entry, "status" => "ERROR", "reason_codes" => ["PACKAGE_MANIFEST_MISSING"] })
        end
        begin
          manifest = read_stored_package(package_dir, entry)
          { "package_id" => manifest.fetch("package_id"), "family" => manifest["family"],
            "status" => "TESTED", "trusted" => false,
            "verified" => false,
            "scope" => real_family?(manifest) ? "artifact identity and RBS/contract/effect compatibility; no contract trust or proof" : "file integrity and declared metadata only" }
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
      manifest = read_stored_package(package_dir, package_id)
      contracts_bytes = read_locked_payload(package_dir, manifest, "contracts")
      routes_doc = JSON.parse(contracts_bytes, allow_duplicate_key: false)
      routes = routes_doc.is_a?(Hash) ? routes_doc["routes"] : nil
      return route_unknown("CONTRACT_ROUTE_MISSING", "contract sidecar has no routes") unless routes.is_a?(Array) && !routes.empty?
      matching_routes = routes.select { |item| item.is_a?(Hash) && item["target"] == target }
      return route_unknown("EXTERNAL_SPEC_MISSING", "no external contract route for #{target}") if matching_routes.empty?
      raise ArgumentError, "contract route target is duplicated" unless matching_routes.length == 1
      route = matching_routes.first
      expected_external = "#{manifest.dig('gem', 'name')}@#{manifest.dig('gem', 'version')}"
      rbs = read_locked_payload(package_dir, manifest, "rbs").force_encoding(Encoding::UTF_8)
      effects = JSON.parse(read_locked_payload(package_dir, manifest, "effects"), allow_duplicate_key: false)
      validate_monitor_route!(route, target, expected_external, rbs, effects)
      monitor = route.fetch("dynamic_monitor")
      package_binding = {
        "manifest_sha256" => Digest::SHA256.hexdigest(canonical_manifest(manifest)),
        "files_sha256" => FILE_FIELDS.to_h { |field| [field, manifest.dig(field, "sha256")] },
        "route_sha256" => Digest::SHA256.hexdigest(canonical_manifest(route)),
        "dynamic_monitor_sha256" => Digest::SHA256.hexdigest(canonical_manifest(monitor)),
        "provenance" => manifest.fetch("provenance")
      }
      {
        "schema" => 1, "status" => "DYNAMIC_MONITOR_ONLY", "package_id" => package_id,
        "target" => target, "external_spec" => expected_external,
        "package_binding" => package_binding,
        "dynamic_monitoring" => { "available" => true, "parameters" => monitor.fetch("parameters"),
          "requires" => monitor.fetch("requires"), "ensures" => monitor.fetch("ensures") },
        "trusted_contract" => { "available" => false, "trusted" => false, "approved" => false },
        "individual_proof" => { "status" => "UNKNOWN", "verified" => false,
          "reason_codes" => ["INDIVIDUAL_PROOF_NOT_ATTACHED"] }
      }
    rescue JSON::ParserError, KeyError, ArgumentError, Errno::ENOENT, Errno::EACCES => error
      route_unknown("PACKAGE_ROUTE_INVALID", error.message, package_id: package_id, target: target)
    rescue StandardError => error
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
      %w[trusted approved].each do |flag|
        if manifest.key?(flag) && manifest[flag] != false
          raise ArgumentError, "#{flag} must be false; package metadata cannot approve trust"
        end
        raise ArgumentError, "stored #{flag} must be false" if stored && !manifest.key?(flag)
      end
      gem = manifest.fetch("gem")
      raise ArgumentError, "gem name/version/range are required" unless gem.is_a?(Hash) && %w[name version version_range].all? { |key| gem[key].is_a?(String) && !gem[key].strip.empty? }
      raise ArgumentError, "gem name is invalid" unless gem.fetch("name").match?(Gem::Specification::VALID_NAME_PATTERN)
      version = Gem::Version.new(gem.fetch("version"))
      range_parts = gem.fetch("version_range").split(",", -1).map(&:strip)
      raise ArgumentError, "gem version range is malformed" if range_parts.empty? || range_parts.any?(&:empty?)
      requirement = Gem::Requirement.new(*range_parts)
      raise ArgumentError, "gem version is outside declared range" unless requirement.satisfied_by?(version)
      raise ArgumentError, "gem platform is required" unless gem["platform"].is_a?(String) && !gem["platform"].strip.empty?
      dependencies = manifest.fetch("dependencies")
      raise ArgumentError, "dependencies must be a list" unless dependencies.is_a?(Array)
      normalized_dependencies = dependencies.map do |dependency|
        unless dependency.is_a?(Hash) && dependency["name"].is_a?(String) && !dependency["name"].strip.empty? &&
            dependency["requirement"].is_a?(String) && !dependency["requirement"].strip.empty? && dependency["type"] == "runtime"
          raise ArgumentError, "runtime dependency name, requirement and type are required"
        end
        raise ArgumentError, "runtime dependency name is invalid" unless dependency.fetch("name").match?(Gem::Specification::VALID_NAME_PATTERN)
        Gem::Dependency.new(dependency.fetch("name"), dependency.fetch("requirement"), :runtime)
      end.sort_by { |dependency| [dependency.name, dependency.requirement.to_s] }
      if dependencies.map { |dependency| [dependency.fetch("name"), dependency.fetch("requirement"), dependency.fetch("type")] } !=
          normalized_dependencies.map { |dependency| [dependency.name, dependency.requirement.to_s, dependency.type.to_s] }
        raise ArgumentError, "runtime dependencies must be sorted and unique"
      end
      scope = manifest["verification_scope"]
      unless scope.is_a?(Array) && !scope.empty? && scope.all? { |item| item.is_a?(String) && !item.strip.empty? } && scope.uniq == scope
        raise ArgumentError, "verification_scope must be a nonempty list of unique nonblank strings"
      end
      provenance = manifest["provenance"]
      unless provenance.is_a?(Hash) && !provenance.empty? && provenance.all? do |key, value|
          key.is_a?(String) && !key.strip.empty? && value.is_a?(String) && !value.strip.empty?
        end
        raise ArgumentError, "provenance must contain nonblank string keys and values"
      end
      if stored
        expected_id = "#{gem.fetch('name')}-#{version}"
        raise ArgumentError, "stored package identity is malformed" unless manifest["package_id"] == expected_id
      elsif manifest.key?("package_id")
        expected_id = "#{gem.fetch('name')}-#{version}"
        raise ArgumentError, "source package_id does not match gem identity" unless manifest["package_id"] == expected_id
      end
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
          raise ArgumentError, "#{field} declaration must be a JSON object or array" unless data.is_a?(Hash) || data.is_a?(Array)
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
      validate_real_family_compatibility!(manifest, root) if real_family?(manifest) || FAMILY_BY_GEM.key?(gem.fetch("name"))
      validate_route_collection!(manifest, root, required: false) unless real_family?(manifest) || FAMILY_BY_GEM.key?(gem.fetch("name"))
      true
    end

    def real_family?(manifest)
      REAL_FAMILIES.key?(manifest["family"])
    end

    def validate_real_family_compatibility!(manifest, root)
      gem = manifest.fetch("gem")
      family = manifest["family"]
      expected_family = FAMILY_BY_GEM[gem.fetch("name")]
      raise ArgumentError, "real family package name is not supported" unless expected_family
      raise ArgumentError, "family does not match artifact gem name" unless family == expected_family
      artifact_path = safe_child(root, manifest.dig("artifact", "path"))
      raise ArgumentError, "real family artifact must be a .gem" unless File.extname(artifact_path) == ".gem"
      artifact_spec = Gem::Package.new(artifact_path).spec
      raise ArgumentError, "real family artifact identity mismatch" unless
        artifact_spec.name == gem.fetch("name") && artifact_spec.version.to_s == gem.fetch("version") &&
        artifact_spec.platform.to_s == gem.fetch("platform")

      contracts = JSON.parse(File.read(safe_child(root, manifest.dig("contracts", "path"))), allow_duplicate_key: false)
      unless contracts.is_a?(Hash) && contracts["schema"] == 1 && contracts["routes"].is_a?(Array) && !contracts["routes"].empty?
        raise ArgumentError, "real family contracts must contain versioned routes"
      end
      targets = contracts.fetch("routes").map do |route|
        raise ArgumentError, "contract routes must be objects" unless route.is_a?(Hash)
        target = route["target"]
        raise ArgumentError, "contract route target is invalid" unless target.is_a?(String) && target.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*(?:#|\.)[a-z_]\w*[!?=]?\z/)
        target
      end
      raise ArgumentError, "contract route targets must be unique" unless targets.uniq.length == targets.length
      unless targets == [REAL_FAMILY_TARGETS.fetch(family)]
        raise ArgumentError, "required contract target is missing or substituted for #{family}"
      end

      validate_route_collection!(manifest, root, required: true)
      true
    end

    def validate_route_collection!(manifest, root, required:)
      contracts = JSON.parse(File.read(safe_child(root, manifest.dig("contracts", "path"))), allow_duplicate_key: false)
      routes = contracts.is_a?(Hash) ? contracts["routes"] : nil
      routes_declared = contracts.is_a?(Hash) && contracts.key?("routes")
      unless routes_declared
        raise ArgumentError, "contracts must contain a routes array" if required
        return true
      end
      raise ArgumentError, "routed contracts must use schema 1" unless contracts["schema"] == 1
      raise ArgumentError, "contract routes must be a nonempty array" unless routes.is_a?(Array) && !routes.empty?
      raise ArgumentError, "contract routes must be objects" unless routes.all? { |route| route.is_a?(Hash) }
      targets = routes.map { |route| route["target"] }
      unless targets.all? { |target| target.is_a?(String) && target.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*(?:#|\.)[a-z_]\w*[!?=]?\z/) }
        raise ArgumentError, "contract route target is invalid"
      end
      raise ArgumentError, "contract route targets must be unique" unless targets.uniq.length == targets.length
      artifact_path = safe_child(root, manifest.dig("artifact", "path"))
      raise ArgumentError, "routed contracts require a gem artifact" unless File.extname(artifact_path).casecmp?(".gem")
      artifact_spec = Gem::Package.new(artifact_path).spec
      gem = manifest.fetch("gem")
      unless artifact_spec.name == gem.fetch("name") && artifact_spec.version.to_s == gem.fetch("version") && artifact_spec.platform.to_s == gem.fetch("platform")
        raise ArgumentError, "routed contract gem artifact identity differs from manifest"
      end
      artifact_dependencies = artifact_spec.runtime_dependencies.map do |dependency|
        { "name" => dependency.name, "requirement" => dependency.requirement.to_s, "type" => dependency.type.to_s }
      end.sort_by { |dependency| [dependency.fetch("name"), dependency.fetch("requirement")] }
      raise ArgumentError, "routed contract gem dependencies differ from manifest" unless artifact_dependencies == manifest.fetch("dependencies")
      expected_external = "#{gem.fetch('name')}@#{gem.fetch('version')}"
      rbs = File.read(safe_child(root, manifest.dig("rbs", "path")))
      effects = JSON.parse(File.read(safe_child(root, manifest.dig("effects", "path"))), allow_duplicate_key: false)
      routes.each { |route| validate_monitor_route!(route, route.fetch("target"), expected_external, rbs, effects) }
      true
    end

    def validate_monitor_route!(route, target, expected_external, rbs, effects)
      external_marker = "# @rubyvow-external-spec #{expected_external}"
      target_marker = "# @rubyvow-target #{target}"
      unless route["external_spec"] == expected_external &&
          rbs.lines.count { |line| line.strip == external_marker } == 1 &&
          rbs.lines.count { |line| line.strip == target_marker } == 1
        raise ArgumentError, "contract route is not bound to the exact gem version and RBS target"
      end
      receiver, separator, method_name = target.rpartition(/#|\./)
      raise ArgumentError, "contract target shape is unsupported" if separator.empty?
      method_kind = separator == "#" ? :instance : :singleton
      signature = method_kind == :singleton ? "def self.#{method_name}:" : "def #{method_name}:"
      raise ArgumentError, "contract route needs an exact RBS signature prefix" unless route["rbs_signature"] == signature
      declarations = rbs_declaration_for(rbs, receiver, method_name, method_kind: method_kind)
      raise ArgumentError, "RBS declaration for #{target} is missing or ambiguous" unless declarations.length == 1
      declaration = declarations.first
      raise ArgumentError, "RBS declaration for #{target} does not match the exact signature prefix" unless declaration.start_with?(signature)
      validate_monitor_compatibility!(route, declaration)
      effect = effects.is_a?(Hash) ? effects[target] : nil
      effect_keys = %w[needs reads writes fails nondeterministic unknown]
      unless effect.is_a?(Hash) && %w[reads writes fails].all? { |key| effect[key].is_a?(Array) } &&
          (effect.keys - effect_keys).empty? && effect.all? do |key, value|
            if %w[nondeterministic unknown].include?(key)
              value == true || value == false
            else
              value.is_a?(Array) && value.all? { |item| item.is_a?(String) && !item.empty? } && value.uniq == value
            end
          end
        raise ArgumentError, "effects metadata is missing or incompatible for #{target}"
      end
      true
    end

    def rbs_declaration_for(rbs, receiver, method_name, method_kind: :instance)
      raise ArgumentError, "unsupported RBS method kind" unless %i[instance singleton].include?(method_kind)
      stack = []
      declarations = []
      lines = rbs.lines
      lines.each_with_index do |line, line_index|
        stripped = line.strip
        next if stripped.empty? || stripped.start_with?("#")
        # RBS comments are never declarations. Only syntactically active lines
        # inside the requested fully-qualified receiver can contribute.
        if (opening = stripped.match(/\A(?:class|module)\s+([A-Z]\w*(?:::[A-Z]\w*)*)\b/))
          stack << [:scope, opening[1].split("::")]
          next
        end
        if stripped.match?(/\Aclass\s+<<\s*self\s*\z/)
          raise ArgumentError, "RBS singleton scope is outside a class or module" if stack.none? { |kind, _| kind == :scope }
          stack << [:singleton, nil]
          next
        end
        if stripped == "end"
          raise ArgumentError, "RBS has an unmatched end" if stack.empty?
          stack.pop
          next
        end
        method = stripped.match(/\Adef\s+(self\.)?([a-z_]\w*[!?=]?)\s*:/)
        next unless method && method[2] == method_name
        current_receiver = stack.select { |kind, _| kind == :scope }.flat_map(&:last).join("::")
        declared_kind = method[1] || stack.any? { |kind, _| kind == :singleton }
        next unless current_receiver == receiver && (declared_kind ? :singleton : :instance) == method_kind
        next_line = lines[(line_index + 1)..].to_a.find { |candidate| !candidate.strip.empty? && !candidate.strip.start_with?("#") }
        declarations << (next_line&.strip&.start_with?("|") ? "#{stripped} | #{next_line.strip}" : stripped)
      end
      raise ArgumentError, "RBS contains an unclosed class, module, or singleton scope" unless stack.empty?
      declarations
    end

    def validate_monitor_compatibility!(route, declaration)
      monitor = route["dynamic_monitor"]
      unless monitor.is_a?(Hash) && monitor["parameters"].is_a?(Hash) &&
          monitor["requires"].is_a?(Array) && monitor["ensures"].is_a?(Array) && !monitor["ensures"].empty? &&
          monitor["requires"].all? { |item| item.is_a?(String) && !item.empty? } &&
          monitor["ensures"].all? { |item| item.is_a?(String) && !item.empty? }
        raise ArgumentError, "dynamic monitor clauses are missing or malformed"
      end
      parsed = declaration.match(/\Adef\s+(?:self\.)?[a-z_]\w*[!?=]?\s*:\s*\((.*?)\)\s*->\s*(.+)\z/)
      raise ArgumentError, "RBS method type is unsupported for dynamic monitor validation" unless parsed
      rbs_parameters = parsed[1].strip.empty? ? {} : split_rbs_parameters(parsed[1]).to_h do |parameter|
        match = parameter.strip.match(/\A(\??)([a-z_]\w*)\s*:\s*(.+)\z/)
        raise ArgumentError, "RBS parameter names and simple types are required for dynamic monitor validation" unless match
        [match[2], match[3]]
      end
      raise ArgumentError, "RBS parameter names are duplicated" unless rbs_parameters.length == split_rbs_parameters(parsed[1]).length
      raise ArgumentError, "optional RBS parameters are unsupported for dynamic monitor validation" if parsed[1].match?(/(?:\A|,)\s*\?/) || parsed[1].match?(/\.\.\.?/)
      raise ArgumentError, "dynamic monitor parameters differ from RBS" unless monitor.fetch("parameters") == rbs_parameters
      rbs_return_type = parsed[2].strip
      raise ArgumentError, "RBS return type is malformed" unless simple_rbs_type?(rbs_return_type)
      raise ArgumentError, "dynamic monitor return type differs from RBS" unless monitor["return_type"] == rbs_return_type
      raise ArgumentError, "dynamic monitor parameter types are malformed" unless monitor.fetch("parameters").all? { |name, type| name.is_a?(String) && name.match?(/\A[a-z_]\w*\z/) && type.is_a?(String) && simple_rbs_type?(type) }
      true
    end

    def split_rbs_parameters(parameters)
      parts = []
      start = 0
      depth = 0
      parameters.each_char.with_index do |char, index|
        depth += 1 if char == "[" || char == "("
        depth -= 1 if char == "]" || char == ")"
        raise ArgumentError, "malformed RBS parameter type" if depth.negative?
        if char == "," && depth.zero?
          parts << parameters[start...index].strip
          start = index + 1
        end
      end
      raise ArgumentError, "malformed RBS parameter type" unless depth.zero?
      parts << parameters[start..].strip unless parameters[start..].to_s.strip.empty?
      parts
    end

    def simple_rbs_type?(type)
      type.is_a?(String) && type.match?(/\A(?:untyped|[A-Za-z_][A-Za-z0-9_:]*(?:\[[A-Za-z0-9_:?, |]+\])?\??)(?:\s*\|\s*(?:untyped|[A-Za-z_][A-Za-z0-9_:]*(?:\[[A-Za-z0-9_:?, |]+\])?\??))*\z/)
    end

    def safe_child(root, relative)
      raise ArgumentError, "package path must be relative" unless relative.is_a?(String) && !relative.empty?
      raise ArgumentError, "absolute package paths are forbidden" if Pathname.new(relative).absolute? || relative.match?(/\A[A-Za-z]:[\\\/]/)
      raise ArgumentError, "package path contains a forbidden component" if relative.tr("\\", "/").split("/").any? { |part| part.empty? || part == "." || part == ".." }
      base = File.expand_path(root)
      raise ArgumentError, "package root symlink is forbidden" if File.symlink?(base)
      candidate = File.expand_path(relative, base)
      raise ArgumentError, "package path escapes its root" unless candidate.start_with?(base + File::SEPARATOR)
      current = base
      relative.tr("\\", "/").split("/").each do |component|
        current = File.join(current, component)
        raise ArgumentError, "package symlink paths are forbidden" if File.symlink?(current)
      end
      base_real = File.realpath(base)
      candidate_real = File.realpath(candidate)
      raise ArgumentError, "package path escapes its root" unless candidate_real.start_with?(base_real + File::SEPARATOR)
      candidate_real
    end

    def canonical_manifest(manifest)
      canonical_value = lambda do |value|
        case value
        when Hash then value.keys.sort.to_h { |key| [key, canonical_value.call(value.fetch(key))] }
        when Array then value.map { |item| canonical_value.call(item) }
        else value
        end
      end
      JSON.generate(canonical_value.call(manifest))
    end

    # Recheck the digest of the exact bytes consumed by a route. The earlier
    # whole-package validation and this read are separate operations, so a
    # concurrent replacement must not slip between them.
    def read_locked_payload(package_dir, manifest, field)
      record = manifest.fetch(field)
      bytes = File.binread(safe_child(package_dir, record.fetch("path")))
      actual = Digest::SHA256.hexdigest(bytes)
      raise ArgumentError, "#{field} payload changed after package validation" unless actual == record.fetch("sha256")
      bytes
    end

    def write_manifest_lock(package_dir, manifest)
      lock = { "schema" => 1, "sha256" => Digest::SHA256.hexdigest(canonical_manifest(manifest)), "trusted" => false }
      File.write(File.join(package_dir, "manifest.lock"), JSON.generate(lock) + "\n")
    end

    def read_stored_package(package_dir, directory_id)
      package_real = File.realpath(package_dir)
      raise ArgumentError, "package directory path is unsafe" unless package_real == File.expand_path(package_dir)
      manifest_path = safe_child(package_real, "package.json")
      lock_path = safe_child(package_real, "manifest.lock")
      manifest = JSON.parse(File.read(manifest_path), allow_duplicate_key: false)
      validate_manifest!(manifest, package_real, stored: true)
      expected_id = "#{manifest.dig('gem', 'name')}-#{manifest.dig('gem', 'version')}"
      unless directory_id == expected_id && manifest["package_id"] == expected_id
        raise ArgumentError, "package identity does not match directory and manifest"
      end
      lock = JSON.parse(File.read(lock_path), allow_duplicate_key: false)
      expected_digest = Digest::SHA256.hexdigest(canonical_manifest(manifest))
      unless lock.is_a?(Hash) && lock["schema"] == 1 && lock["trusted"] == false && lock["sha256"] == expected_digest
        raise ArgumentError, "installed manifest differs from install-time lock"
      end
      manifest
    end

    def validate_stored_package!(package_dir, package_id, manifest)
      read_stored_package(package_dir, package_id)
      stored = JSON.parse(File.read(safe_child(package_dir, "package.json")), allow_duplicate_key: false)
      raise ArgumentError, "stored manifest changed during install" unless canonical_manifest(manifest) == canonical_manifest(stored)
      true
    end

    def deep_copy(value)
      JSON.parse(JSON.generate(value))
    end
  end
end
