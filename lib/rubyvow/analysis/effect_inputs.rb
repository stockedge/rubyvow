# frozen_string_literal: true

require "json"
require "digest"
require "pathname"
require "rubygems/package"
require_relative "../frontend/source"
require_relative "../build"

module RubyVow
  module Analysis
    module EffectInputs
      module_function

      KEYS = %w[needs reads writes fails].freeze

      def resolve(path, bytes, manifest_path: nil)
        source = bytes.dup.force_encoding(Encoding::UTF_8)
        raise ArgumentError, "effect input is not valid UTF-8" unless source.valid_encoding?
        extension = File.extname(path)
        sidecar_path = extension == ".rbvs" ? path : File.join(File.dirname(path), "#{File.basename(path, extension)}.rbvs")
        sidecar_bytes = nil
        analyzed_line_map = nil
        if extension == ".rbvs"
          source_path = path.sub(/\.rbvs\z/, ".rb")
          raise ArgumentError, "sidecar implementation does not exist" unless File.file?(source_path)
          sidecar_bytes = bytes
          parsed = Frontend::Source.new(path, source, source_path: source_path).parse
          analyzed = parsed.implementation_source
          raise ArgumentError, "sidecar implementation is invalid" unless analyzed
          implementation_contracts = Frontend::Source.new(source_path, analyzed).parse
          if analyzed.match?(/^\s*#\s*@vow\s+(?:verified|total)\b/m) && !Array(implementation_contracts.errors).empty?
            raise ArgumentError, "implementation comment contract is invalid"
          end
          duplicate_targets = Array(implementation_contracts.methods).map { |method| method[:target] } &
            Array(parsed.methods).map { |method| method[:target] }
          raise ArgumentError, "source and sidecar both declare effects for #{duplicate_targets.first}" unless duplicate_targets.empty?
          raise ArgumentError, "sidecar has no effect contract" if Array(parsed.methods).empty?
        else
          parsed = Frontend::Source.new(path, source).parse
          if extension != ".rbv" && File.file?(sidecar_path)
            sidecar_bytes = File.binread(sidecar_path)
            sidecar = sidecar_bytes.dup.force_encoding(Encoding::UTF_8)
            raise ArgumentError, "sidecar is not valid UTF-8" unless sidecar.valid_encoding?
            parsed_sidecar = Frontend::Source.new(sidecar_path, sidecar, source_path: path).parse
            unless parsed_sidecar.implementation_source&.b == bytes.b
              raise ArgumentError, "sidecar implementation changed during analysis"
            end
            errors = Array(parsed_sidecar.errors)
            side_methods = Array(parsed_sidecar.methods)
            duplicate_targets = Array(parsed.methods).map { |method| method[:target] } & side_methods.map { |method| method[:target] }
            raise ArgumentError, "source and sidecar both declare effects for #{duplicate_targets.first}" unless duplicate_targets.empty?
            raise ArgumentError, errors.map { |error| [error[:code], error[:message]].compact.join(": ") }.join("; ") unless errors.empty?
            parsed = Struct.new(:methods, :errors).new(Array(parsed.methods) + side_methods,
              Array(parsed.errors) + Array(parsed_sidecar.errors))
          end
          analyzed = if extension == ".rbv"
                       erased, analyzed_line_map, = Build.erase(path, bytes, File.basename(path).sub(/\.rbv\z/, ".rb"),
                         rewrite_unchecked: false)
                       erased
                     else
                       source
                     end
        end

        claims_present = extension == ".rbv" || extension == ".rbvs" ||
          source.match?(/^\s*#\s*@vow\s+(?:verified|total)\b/m) || !sidecar_bytes.nil?
        errors = claims_present ? Array(parsed.errors) : Array(parsed.errors).select { |error| effect_error?(error) }
        raise ArgumentError, errors.map { |error| [error[:code], error[:message]].compact.join(": ") }.join("; ") unless errors.empty?
        methods = Array(parsed.methods)
        manifest = nil
        manifest_bytes = nil
        if manifest_path
          manifest_bytes = File.binread(manifest_path)
          manifest = JSON.parse(manifest_bytes, allow_duplicate_key: false)
          unless manifest.is_a?(Hash) && manifest["target"].is_a?(String) && manifest["external_effects"].is_a?(Hash)
            raise ArgumentError, "manifest fields are malformed"
          end
          raise ArgumentError, "manifest nondeterministic belongs in declared_effects" if manifest.key?("nondeterministic")
        end
        target = manifest && manifest["target"]
        selected = target ? methods.select { |method| method[:target] == target } : methods
        if methods.any?
          raise ArgumentError, "source effect target is missing or ambiguous" unless selected.one?
          row = from_clauses(selected.first[:clauses])
        else
          raise ArgumentError, "effects requires --manifest when no source effect rows are declared" unless manifest
          row = normalize(manifest["declared_effects"])
          raise ArgumentError, "manifest declared_effects must contain effect arrays" unless row
        end
        target ||= selected.first[:target]
        analyzed_definition_line = if selected.one?
                                     method = selected.first
                                     if analyzed_line_map
                                       mapped = analyzed_line_map.find { |entry| entry["source_line"] == method[:header_line] }
                                       mapped && mapped["generated_line"]
                                     elsif method[:body_line].is_a?(Integer)
                                       method[:body_line] - 1
                                     end
                                   end
        external = manifest ? manifest["external_effects"] : {}
        validate_external_package_pins!(external, manifest_path) if manifest
        if manifest && manifest.key?("declared_effects")
          supplied = normalize(manifest["declared_effects"])
          raise ArgumentError, "manifest declared_effects conflicts with source declaration" unless supplied == row
        end
        bindings = { "input" => Digest::SHA256.hexdigest(bytes), "analyzed" => Digest::SHA256.hexdigest(analyzed) }
        bindings["sidecar"] = Digest::SHA256.hexdigest(sidecar_bytes) if sidecar_bytes
        bindings["manifest"] = Digest::SHA256.hexdigest(manifest_bytes) if manifest_bytes
        typed_method = if selected.one? && analyzed_definition_line.is_a?(Integer) && analyzed_definition_line.positive?
                         selected.first
                       end
        yield_clauses = selected.one? ? Array(selected.first[:clauses]).select { |clause| clause[:kind].to_s == "yields" } : []
        raise ArgumentError, "source yield bound is duplicated" if yield_clauses.length > 1
        yield_bound = yield_clauses.first && yield_clauses.first[:text].to_s
        if yield_bound && !%w[once at_most_once many].include?(yield_bound)
          raise ArgumentError, "source yield bound is malformed"
        end
        { source: analyzed, target: target, typed_method: typed_method,
          rubyvow_unchecked_source: extension == ".rbv" ? analyzed : nil,
          yield_bound: yield_bound, yield_contract: selected.one? ? selected.first : nil,
          analyzed_definition_line: analyzed_definition_line,
          declared_effects: row,
          external_effects: external, binding_digests: bindings }
      end

      def validate_external_package_pins!(external, manifest_path)
        external.each_value do |record|
          next unless record.is_a?(Hash) && (record.key?("id") || record.key?(:id)) &&
            (record.key?("effects") || record.key?(:effects))
          package = record["package"] || record[:package]
          next unless package.is_a?(Hash)
          relative = package["artifact_path"] || package[:artifact_path]
          digest = package["artifact_sha256"] || package[:artifact_sha256]
          raise ArgumentError, "external package artifact path and digest are required" unless relative.is_a?(String) && digest.is_a?(String)
          normalized = relative.tr("\\", "/")
          raise ArgumentError, "external package artifact path must be relative" if Pathname.new(normalized).absolute? || normalized.match?(/\A[A-Za-z]:/) || normalized.split("/").any? { |part| part.empty? || part == "." || part == ".." }
          root = File.realpath(File.dirname(manifest_path))
          candidate = File.expand_path(normalized, root)
          raise ArgumentError, "external package artifact escapes manifest directory" unless candidate.start_with?(root + File::SEPARATOR)
          current = root
          normalized.split("/").each do |part|
            current = File.join(current, part)
            raise ArgumentError, "external package artifact symlink is forbidden" if File.symlink?(current)
          end
          raise ArgumentError, "external package artifact is missing" unless File.file?(candidate)
          actual_digest = Digest::SHA256.file(candidate).hexdigest
          raise ArgumentError, "external package artifact digest mismatch" unless actual_digest == digest
          begin
            spec = Gem::Package.new(candidate).spec
          rescue Gem::Exception => error
            raise ArgumentError, "external package artifact is not a valid gem: #{error.message}"
          end
          name = package["name"] || package[:name]
          version = package["version"] || package[:version]
          platform = package["platform"] || package[:platform]
          raise ArgumentError, "external package artifact identity mismatch" unless
            spec.name == name && spec.version.to_s == version && spec.platform.to_s == platform
        end
        true
      end
      private_class_method :validate_external_package_pins!

      def effect_error?(error)
        error.is_a?(Hash) && (error[:code].to_s.match?(/EFFECT|PURE/) || %w[TARGET_NOT_FOUND DUPLICATE_TARGET ORPHAN_ANNOTATION].include?(error[:code].to_s))
      end

      def effect_clause?(clause)
        clause.is_a?(Hash) && (%w[needs reads writes fails].include?(clause[:kind].to_s) || %w[pure nondeterministic].include?(clause[:kind].to_s))
      end

      def from_clauses(clauses)
        row = KEYS.to_h { |key| [key, []] }
        row["nondeterministic"] = false
        Array(clauses).each do |clause|
          kind = clause[:kind].to_s
          row["nondeterministic"] = true if kind == "nondeterministic"
          next if kind == "pure"
          next unless KEYS.include?(kind)
          names = clause[:text].to_s == "none" ? [] : clause[:text].to_s.split(",").map(&:strip)
          row[kind].concat(names)
        end
        KEYS.each { |key| row[key] = row[key].uniq.sort }
        row
      end

      def normalize(value)
        return nil unless value.is_a?(Hash) && value.keys.map(&:to_s).all? { |key| KEYS.include?(key) || key.to_s == "nondeterministic" }
        nondeterministic = value.key?("nondeterministic") ? value["nondeterministic"] : value.fetch(:nondeterministic, false)
        return nil unless [true, false].include?(nondeterministic)
        normalized = KEYS.to_h do |key|
          present = value.key?(key) || value.key?(key.to_sym)
          list = value.key?(key) ? value[key] : value[key.to_sym]
          list = [] unless present
          return nil unless list.is_a?(Array) && list.all? { |name| name.is_a?(String) && name.match?(Frontend::Source::EFFECT_NAME) }
          [key, list.uniq.sort]
        end
        normalized.merge("nondeterministic" => nondeterministic)
      end
    end
  end
end
