# frozen_string_literal: true

module RubyVow
  module Runtime
    class ResourceReleaseError < StandardError
      attr_reader :failures, :primary_error

      def initialize(failures)
        first = failures.fetch(0)
        @primary_error = first.fetch("exception")
        @failures = failures.map do |failure|
          failure.reject { |key, _| key == "exception" }.freeze
        end.freeze
        super("resource release failed in #{first.fetch('name')}: #{first.fetch('message')}")
      end
    end

    # Acquires a declared dependency graph once in stable topological order and
    # invokes release for each successful acquisition in reverse order. This is
    # a runtime cleanup helper; it cannot prevent aliases from escaping.
    class ResourceScope
      Definition = Struct.new(:name, :needs, :acquire, :release, :service, :wrapper_for, :root, keyword_init: true)

      def initialize(definitions, allowed_roots: nil)
        raise ArgumentError, "definitions must be an Array" unless definitions.is_a?(Array)
        @allowed_roots = allowed_roots&.map(&:to_s)
        @definitions = definitions.map { |d| normalize(d) }
        names = @definitions.map(&:name)
        raise ArgumentError, "duplicate resource name" unless names.uniq == names
        missing = @definitions.flat_map { |definition| definition.needs + Array(definition.wrapper_for) }.uniq - names
        raise ArgumentError, "missing resource dependencies: #{missing.join(', ')}" unless missing.empty?
        validate_services!
        @order = topological_order
        @instances = {}
        @events = []
      end

      attr_reader :events

      def run
        primary = nil
        begin
          @order.each do |definition|
            @events << ["acquire", definition.name]
            dependencies = dependency_view(definition)
            if definition.wrapper_for
              @instances[definition.name] = definition.acquire.call(@instances.fetch(definition.wrapper_for), dependencies)
            else
              @instances[definition.name] = definition.acquire.call(dependencies)
            end
          end
          yield self
        rescue StandardError => error
          primary = error
          raise
        ensure
          failures = release_all
          if primary
            release_errors = failures.map { |failure| failure.reject { |key, _| key == "exception" }.freeze }
            unless failures.empty?
              prior = primary.instance_variable_get(:@rubyvow_resource_release_errors) || []
              primary.instance_variable_set(:@rubyvow_resource_release_errors, (prior + release_errors).freeze)
            end
          elsif !failures.empty?
            raise ResourceReleaseError.new(failures), cause: failures.first.fetch("exception")
          end
        end
      end

      def fetch(name)
        key = name.to_s
        raise KeyError, "resource not acquired: #{key}" unless @instances.key?(key)
        @instances.fetch(key)
      end

      def service(name)
        key = name.to_s
        candidates = @order.select { |definition| definition.service == key }
        raise KeyError, "service not acquired: #{key}" if candidates.empty?
        outermost = candidates.find do |candidate|
          candidates.none? { |wrapper| wrapper.wrapper_for == candidate.name }
        end
        raise ArgumentError, "ambiguous provider chain for #{key}" unless outermost
        @instances.fetch(outermost.name)
      end

      def release_errors_for(error)
        error.instance_variable_get(:@rubyvow_resource_release_errors) || []
      end

      private

      def normalize(value)
        d = value.is_a?(Definition) ? value : Definition.new(**value)
        name = d.name.to_s
        needs = Array(d.needs).map(&:to_s)
        raise ArgumentError, "invalid resource name: #{name}" unless name.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
        raise ArgumentError, "resource acquire and release must be callable" unless d.acquire.respond_to?(:call) && d.release.respond_to?(:call)
        service = (d.service || name).to_s
        wrapper_for = d.wrapper_for&.to_s
        root = d.root&.to_s
        raise ArgumentError, "invalid service name: #{service}" unless service.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
        Definition.new(name: name, needs: needs.freeze, acquire: d.acquire, release: d.release,
                       service: service, wrapper_for: wrapper_for, root: root)
      end

      def validate_services!
        @definitions.group_by(&:service).each do |service, providers|
          if @allowed_roots
            unauthorized = providers.find { |provider| !provider.root || !@allowed_roots.include?(provider.root) }
            if unauthorized
              root = unauthorized.root || "<missing>"
              raise ArgumentError, "provider #{unauthorized.name} cannot acquire authority root #{root}"
            end
          end
          base = providers.reject(&:wrapper_for)
          raise ArgumentError, "duplicate provider for #{service} without a wrapper" if base.length > 1
          if providers.length > 1 && base.empty?
            raise ArgumentError, "provider chain for #{service} needs a base provider"
          end
          providers.select(&:wrapper_for).each do |wrapper|
            target = @definitions.find { |provider| provider.name == wrapper.wrapper_for }
            raise ArgumentError, "wrapper #{wrapper.name} has missing target #{wrapper.wrapper_for}" unless target
            raise ArgumentError, "wrapper #{wrapper.name} targets another service" unless target.service == service
            raise ArgumentError, "wrapper #{wrapper.name} must list its target in needs" unless wrapper.needs.include?(target.name)
          end
          outermost = providers.reject do |provider|
            providers.any? { |wrapper| wrapper.wrapper_for == provider.name }
          end
          raise ArgumentError, "provider chain for #{service} has multiple outermost providers" unless outermost.length == 1
        end
      end

      def topological_order
        pending = @definitions.dup
        result = []
        until pending.empty?
          ready = pending.select { |d| (d.needs + Array(d.wrapper_for) - result.map(&:name)).empty? }
          raise ArgumentError, "cyclic resource dependencies" if ready.empty?
          result.concat(ready)
          pending -= ready
        end
        result
      end

      def dependency_view(definition)
        definition.needs.to_h { |name| [name, @instances.fetch(name)] }.freeze
      end

      def release_all
        failures = []
        @order.reverse_each do |definition|
          next unless @instances.key?(definition.name)
          @events << ["release", definition.name]
          begin
            definition.release.call(@instances.fetch(definition.name))
          rescue StandardError => error
            failures << { "name" => definition.name, "class" => error.class.name,
              "message" => error.message, "exception" => error }
          end
        end
        @instances.clear
        failures
      end
    end
  end
end
