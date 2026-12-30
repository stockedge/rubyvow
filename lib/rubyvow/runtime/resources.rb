# frozen_string_literal: true

module RubyVow
  module Runtime
    class ResourceReleaseError < StandardError
      attr_reader :failures

      def initialize(failures)
        @failures = failures.freeze
        super("#{failures.length} resource release operation(s) failed")
      end
    end

    # Acquires a declared dependency graph once in stable topological order and
    # invokes release for each successful acquisition in reverse order. This is
    # a runtime cleanup helper; it cannot prevent aliases from escaping.
    class ResourceScope
      Definition = Struct.new(:name, :needs, :acquire, :release, keyword_init: true)

      def initialize(definitions)
        raise ArgumentError, "definitions must be an Array" unless definitions.is_a?(Array)
        @definitions = definitions.map { |d| normalize(d) }
        names = @definitions.map(&:name)
        raise ArgumentError, "duplicate resource name" unless names.uniq == names
        missing = @definitions.flat_map(&:needs).uniq - names
        raise ArgumentError, "missing resource dependencies: #{missing.join(', ')}" unless missing.empty?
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
            @instances[definition.name] = definition.acquire.call(dependency_view(definition))
          end
          yield self
        rescue StandardError => error
          primary = error
          raise
        ensure
          failures = release_all
          if primary
            primary.instance_variable_set(:@rubyvow_resource_release_errors, failures) unless failures.empty?
          elsif !failures.empty?
            raise ResourceReleaseError, failures
          end
        end
      end

      def fetch(name)
        key = name.to_s
        raise KeyError, "resource not acquired: #{key}" unless @instances.key?(key)
        @instances.fetch(key)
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
        Definition.new(name: name, needs: needs.freeze, acquire: d.acquire, release: d.release)
      end

      def topological_order
        pending = @definitions.dup
        result = []
        until pending.empty?
          ready = pending.select { |d| (d.needs - result.map(&:name)).empty? }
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
            failures << { "name" => definition.name, "class" => error.class.name, "message" => error.message }
          end
        end
        @instances.clear
        failures
      end
    end
  end
end
