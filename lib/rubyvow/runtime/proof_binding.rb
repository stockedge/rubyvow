# frozen_string_literal: true

require "digest"
require "json"
require "prism"
require "thread"
require_relative "../core"

module RubyVow
  module Runtime
    # An in-process lease for a statically checked method and explicitly listed
    # callees. Validate it before relying on the binding. This is not a monitor
    # for changes that happen between validations.
    module ProofBinding
      class StaleProofBinding < StandardError
        attr_reader :validation

        def initialize(validation)
          @validation = validation
          super("statically checked runtime binding is #{validation.fetch('status')}: #{validation['reason']}")
        end
      end

      class LeaseBoundHash < Hash
        def initialize(values, lease)
          values.each { |key, value| self[key] = value }
          @proof_lease = lease
          freeze
        end

        private

        attr_reader :proof_lease
      end

      class Lease
        attr_reader :target, :dependencies, :digest

        def initialize(target:, dependencies:, digest:, receivers:, methods:)
          @target = target
          @dependencies = dependencies
          @digest = digest
          @receivers = receivers.freeze
          @methods = methods.freeze
          @released = false
          @lock = Mutex.new
        end

        def released? = @lock.synchronize { @released }

        def matches?(receivers, methods)
          @lock.synchronize do
            return false if @released
            @receivers.length == receivers.length && @receivers.zip(receivers).all? { |prior, current| prior.equal?(current) } &&
              @methods.length == methods.length && @methods.zip(methods).all? { |prior, current| prior == current }
          end
        end

        def release!
          @lock.synchronize do
            @released = true
            @receivers = nil
            @methods = nil
          end
          true
        end
      end

      UNRESOLVED_KERNEL_CALLS = %w[Array Pathname raise].freeze

      module_function

      def capture(target:, dependencies: [])
        target_value = target.to_s.dup.freeze
        dependency_values = dependencies.is_a?(Array) ? dependencies.map { |item| item.to_s.dup.freeze }.freeze : dependencies
        identity = identity_for(target_value, dependency_values)
        return identity unless identity.fetch("status") == "BOUND"
        lease = Lease.new(target: target_value, dependencies: dependency_values,
          digest: identity.fetch(:binding).fetch("digest").freeze,
          receivers: identity.fetch(:receivers), methods: identity.fetch(:methods))
        LeaseBoundHash.new(deep_freeze(identity.fetch(:binding)), lease)
      rescue NameError, TypeError, ArgumentError => error
        unknown(target, "runtime target lookup failed: #{error.class}")
      rescue StandardError => error
        unknown(target, "runtime identity unavailable: #{error.class}")
      end

      # Resolve direct RubyVow method calls in the target's loaded source. Calls
      # on local values and non-RubyVow constants remain part of the runtime TCB.
      # A recognized RubyVow call that cannot be resolved makes the binding UNKNOWN.
      def capture_static(target:)
        parsed = parse_target(target.to_s)
        return unknown(target, "runtime target syntax is unsupported") unless parsed
        receiver = resolve_constant(parsed.fetch(:constant))
        return unknown(target, "runtime target constant is unresolved or autoloaded") unless receiver.is_a?(Module)
        method = if parsed.fetch(:singleton)
                   receiver.singleton_class.instance_method(parsed.fetch(:name))
                 else
                   receiver.instance_method(parsed.fetch(:name))
                 end
        dependencies = statically_resolved_dependencies(target.to_s, method, receiver)
        return unknown(target, "static dependency scan is unavailable") unless dependencies
        capture(target: target, dependencies: dependencies)
      rescue StandardError => error
        unknown(target, "static dependency scan failed: #{error.class}")
      end

      def validate(binding)
        return { "status" => "UNKNOWN", "reason" => "malformed proof binding" } unless
          binding.is_a?(LeaseBoundHash) && binding["status"] == "BOUND" && binding["target"].is_a?(String) &&
          binding["digest"].is_a?(String) && binding["digest"].match?(/\A[0-9a-f]{64}\z/)
        lease = binding.send(:proof_lease)
        return { "status" => "UNKNOWN", "reason" => "proof binding lease was released" } if lease.released?
        unless binding.fetch("target") == lease.target && binding.fetch("digest") == lease.digest &&
            Array(binding.dig("material", "dependencies")) == lease.dependencies
          return { "status" => "STALE", "reason" => "proof binding payload differs from its private lease" }
        end

        current = identity_for(lease.target, lease.dependencies)
        return { "status" => "UNKNOWN", "reason" => current["reason"] } unless current.fetch("status") == "BOUND"
        if lease.matches?(current.fetch(:receivers), current.fetch(:methods)) &&
            current.fetch(:binding).fetch("digest") == lease.digest
          return { "status" => "VALID", "digest" => lease.digest }
        end
        { "status" => "STALE", "reason" => "runtime target, callee, lookup order, loaded implementation, or environment changed",
          "previous_digest" => lease.digest, "current_digest" => current.fetch(:binding).fetch("digest") }
      rescue StandardError => error
        { "status" => "UNKNOWN", "reason" => "runtime identity unavailable: #{error.class}" }
      end

      def guard(binding)
        validation = validate(binding)
        raise StaleProofBinding, validation unless validation.fetch("status") == "VALID"
        yield
      end

      def release!(binding)
        return false unless binding.is_a?(LeaseBoundHash)
        binding.send(:proof_lease).release!
      end

      def identity_for(target, dependencies)
        unless dependencies.is_a?(Array) && dependencies.all? { |item| item.is_a?(String) } && dependencies.uniq == dependencies
          return { "status" => "UNKNOWN", "reason" => "dependencies must be unique explicit method targets" }
        end
        targets = [target.to_s] + dependencies
        resolved = targets.map do |method_target|
          parsed = parse_target(method_target)
          return { "status" => "UNKNOWN", "reason" => "unresolved method target: #{method_target}" } unless parsed
          receiver = resolve_constant(parsed.fetch(:constant))
          return { "status" => "UNKNOWN", "reason" => "constant is unresolved or autoloaded: #{method_target}" } unless receiver.is_a?(Module)
          method = if parsed.fetch(:singleton)
                     receiver.singleton_class.instance_method(parsed.fetch(:name))
                   else
                     receiver.instance_method(parsed.fetch(:name))
                   end
          return { "status" => "UNKNOWN", "reason" => "method is unresolved: #{method_target}" } unless method
          chain = method_chain(method)
          { target: method_target, receiver: receiver, method: method,
            material: { "target" => method_target, "receiver_object_id" => receiver.object_id,
              "lookup_ancestors" => lookup_ancestors(receiver, parsed.fetch(:singleton)),
              "method_chain" => chain, "source_files" => source_files(chain) } }
        end
        material = {
          "schema" => 1, "target" => target.to_s, "dependencies" => dependencies.dup,
          "resolved_methods" => resolved.map { |entry| entry.fetch(:material) },
          "environment_digest" => RubyVow::Core.environment_digest,
          "loaded_gems" => loaded_gem_identity
        }
        digest = Digest::SHA256.hexdigest(JSON.generate(material))
        { "status" => "BOUND", receivers: resolved.map { |entry| entry.fetch(:receiver) },
          methods: resolved.map { |entry| entry.fetch(:method) },
          binding: { "schema" => 1, "target" => target.to_s, "status" => "BOUND",
            "digest" => digest, "material" => material } }
      end

      def parse_target(target)
        return nil unless target.is_a?(String)
        match = target.match(/\A((?:::)?[A-Z]\w*(?:::[A-Z]\w*)*)([.#])([a-zA-Z_]\w*[!?=]?)\z/)
        return nil unless match
        { constant: match[1].delete_prefix("::"), singleton: match[2] == ".", name: match[3].to_sym }
      end

      def resolve_constant(path)
        path.split("::").reduce(Object) do |scope, name|
          return nil unless scope.const_defined?(name, false) && !scope.autoload?(name)
          scope.const_get(name, false)
        end
      end

      def method_chain(method)
        chain = []
        current = method
        while current && chain.length < 128
          owner = current.owner
          chain << {
            "owner" => owner.name, "owner_object_id" => owner.object_id,
            "definition_identity" => current.hash,
            "source_location" => current.source_location,
            "parameters" => current.parameters.map { |kind, name| [kind.to_s, name&.to_s] }
          }
          current = current.super_method if current.respond_to?(:super_method)
        end
        chain
      end

      def lookup_ancestors(receiver, singleton)
        target = singleton ? receiver.singleton_class : receiver
        target.ancestors.map { |ancestor| [ancestor.name, ancestor.object_id] }
      end

      def source_files(chain)
        paths = chain.filter_map { |entry| entry["source_location"]&.first }.uniq
        paths.sort.map do |path|
          absolute = File.expand_path(path)
          { "path" => absolute, "sha256" => File.file?(absolute) ? Digest::SHA256.file(absolute).hexdigest : nil }
        end
      end

      def loaded_gem_identity
        return [] unless defined?(Gem) && Gem.respond_to?(:loaded_specs)
        Gem.loaded_specs.values.sort_by(&:name).map do |spec|
          gemspec = spec.loaded_from
          root = File.expand_path(spec.full_gem_path)
          loaded_files = $LOADED_FEATURES.filter_map do |feature|
            absolute = File.expand_path(feature)
            next unless absolute.start_with?(root + File::SEPARATOR) && File.file?(absolute)
            [absolute.delete_prefix(root + File::SEPARATOR), Digest::SHA256.file(absolute).hexdigest]
          end.sort_by(&:first)
          { "name" => spec.name, "version" => spec.version.to_s, "platform" => spec.platform.to_s,
            "full_gem_path" => root,
            "gemspec_sha256" => gemspec && File.file?(gemspec) ? Digest::SHA256.file(gemspec).hexdigest : nil,
            "loaded_feature_digests" => loaded_files }
        end
      end

      def statically_resolved_dependencies(target, method, receiver)
        source_path, source_line = method.source_location
        return nil unless source_path && File.file?(source_path)
        parsed = Prism.parse_file(source_path)
        return nil unless parsed.success?
        definition = find_nodes(parsed.value).find do |node|
          node.is_a?(Prism::DefNode) && node.name == parse_target(target).fetch(:name) &&
            node.location.start_line == source_line
        end
        return nil unless definition
        dependencies = []
        collect_calls(definition.body) do |call|
          name = call.name.to_s
          target_name = if call.receiver.nil?
                          if receiver.respond_to?(name, true)
                            "#{parse_target(target).fetch(:constant)}.#{name}"
                          elsif UNRESOLVED_KERNEL_CALLS.include?(name)
                            nil
                          else
                            return nil
                          end
                        elsif (constant = call.receiver.slice) && constant.start_with?("RubyVow::")
                          "#{constant}.#{name}"
                        end
          next unless target_name && target_name != target
          dependencies << target_name unless dependencies.include?(target_name)
        end
        dependencies
      end

      def find_nodes(node, found = [])
        return found unless node.respond_to?(:child_nodes)
        found << node
        node.compact_child_nodes.each { |child| find_nodes(child, found) }
        found
      end

      def collect_calls(node, &block)
        return unless node.respond_to?(:child_nodes)
        return if node.is_a?(Prism::DefNode)
        block.call(node) if node.is_a?(Prism::CallNode)
        node.compact_child_nodes.each { |child| collect_calls(child, &block) }
      end

      def deep_freeze(value)
        case value
        when Hash then value.each { |key, item| deep_freeze(key); deep_freeze(item) }.freeze
        when Array then value.each { |item| deep_freeze(item) }.freeze
        when String then value.freeze
        else value
        end
      end

      def unknown(target, reason)
        { "schema" => 1, "target" => target.to_s, "status" => "UNKNOWN", "reason" => reason }
      end

      private_class_method :identity_for, :parse_target, :resolve_constant, :method_chain,
        :lookup_ancestors, :source_files, :loaded_gem_identity, :statically_resolved_dependencies,
        :find_nodes, :collect_calls, :deep_freeze, :unknown
    end
  end
end
