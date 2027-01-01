# frozen_string_literal: true

require "weakref"
require_relative "services"

module RubyVow
  module Runtime
    # Integer IDs preserve object identity even when an exception overrides
    # eql?. Weak references avoid retaining exceptions; ordinary keys also get
    # finalizers, and frozen-key records are pruned on later registry access.
    RESOURCE_RELEASE_ERRORS = {}
    RESOURCE_RELEASE_ERRORS_LOCK = Mutex.new

    def self.release_error_finalizer(object_id, token)
      proc do
        if RESOURCE_RELEASE_ERRORS_LOCK.try_lock
          begin
            record = RESOURCE_RELEASE_ERRORS[object_id]
            RESOURCE_RELEASE_ERRORS.delete(object_id) if record && record[2].equal?(token)
          ensure
            RESOURCE_RELEASE_ERRORS_LOCK.unlock
          end
        end
      rescue StandardError
        # Finalizers must not surface bookkeeping failures.
      end
    end
    private_class_method :release_error_finalizer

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
      Definition = Struct.new(:name, :needs, :acquire, :release, :service, :wrapper_for, :root, :provider, keyword_init: true)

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
        rescue Exception => error
          # Re-raise every exception, including SystemExit. Recording the
          # locally raised object lets ensure distinguish it from an exception
          # already being handled by the caller.
          primary = error
          raise
        ensure
          begin
            failures = release_all
          rescue Exception => cleanup_error
            # Preserve fatal/non-StandardError exits from cleanup. The original
            # body exception remains their cause when one was already active.
            raise cleanup_error, cause: primary if primary && !cleanup_error.equal?(primary)
            raise
          end
          if primary
            record_release_errors(primary, failures) unless failures.empty?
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

      def call(service_name, operation, *args, **kwargs, &block)
        method_name = operation.to_s
        unless method_name.match?(/\A[a-z_]\w*[!?=]?\z/)
          raise ArgumentError, "invalid service operation: #{method_name}"
        end
        instance = service(service_name)
        begin
          implementation = instance.class.public_instance_method(method_name)
        rescue NameError
          raise ServiceContractError, "#{instance.class} does not provide instance operation #{method_name} for #{service_name}"
        end
        if [BasicObject, Object, Kernel].include?(implementation.owner)
          raise ServiceContractError, "#{method_name} is not a provider-defined instance operation for #{service_name}"
        end
        implementation.bind_call(instance, *args, **kwargs, &block)
      end

      def release_errors_for(error)
        id = error.object_id
        RESOURCE_RELEASE_ERRORS_LOCK.synchronize do
          prune_release_error_records
          record = RESOURCE_RELEASE_ERRORS[id]
          record && record[0].__getobj__.equal?(error) ? record[1] : []
        end
      rescue WeakRef::RefError
        []
      end

      private

      def normalize(value)
        d = value.is_a?(Definition) ? value : Definition.new(**value)
        name = d.name.to_s
        needs = Array(d.needs).map(&:to_s)
        raise ArgumentError, "invalid resource name: #{name}" unless name.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
        service = (d.service || name).to_s
        wrapper_for = d.wrapper_for&.to_s
        root = d.root&.to_s
        raise ArgumentError, "invalid service name: #{service}" unless service.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
        acquire = d.acquire
        release = d.release
        if d.provider
          provider = d.provider
          raise ArgumentError, "resource provider must be a Class" unless provider.is_a?(Class)
          raise ArgumentError, "class provider cannot mix provider: with acquire/release callbacks" if acquire || release
          unless provider.respond_to?(:acquire) && provider.respond_to?(:release)
            raise ArgumentError, "class provider #{provider} must define both acquire and release"
          end
          acquire = if wrapper_for
                      ->(inner, _dependencies) { provider.public_send(:acquire, inner) }
                    else
                      ->(_dependencies) { provider.public_send(:acquire) }
                    end
          release = ->(instance) { provider.public_send(:release, instance) }
        end
        raise ArgumentError, "resource acquire and release must be callable" unless acquire.respond_to?(:call) && release.respond_to?(:call)
        Definition.new(name: name, needs: needs.freeze, acquire: acquire, release: release,
                       service: service, wrapper_for: wrapper_for, root: root, provider: d.provider)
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
            # Keep going after ordinary Ruby failures. Non-StandardError exits
            # (including SystemExit, signals and VM-fatal exceptions) propagate;
            # forced termination and VM failure are outside the RV30 guarantee.
            failures << { "name" => definition.name, "class" => error.class.name,
              "message" => error.message, "exception" => error }
          end
        end
        @instances.clear
        failures
      end

      def record_release_errors(error, failures)
        details = failures.map { |failure| failure.reject { |key, _| key == "exception" }.freeze }
        id = error.object_id
        RESOURCE_RELEASE_ERRORS_LOCK.synchronize do
          prune_release_error_records
          record = RESOURCE_RELEASE_ERRORS[id]
          prior = []
          token = Object.new
          register_finalizer = true
          if record
            begin
              if record[0].__getobj__.equal?(error)
                prior = record[1]
                token = record[2]
                register_finalizer = false
              end
            rescue WeakRef::RefError
              prior = []
            end
          end
          RESOURCE_RELEASE_ERRORS[id] = [WeakRef.new(error), (prior + details).freeze, token]
          if register_finalizer && !error.frozen?
            ObjectSpace.define_finalizer(error, RubyVow::Runtime.send(:release_error_finalizer, id, token))
          end
        end
      end

      def prune_release_error_records
        RESOURCE_RELEASE_ERRORS.delete_if do |_id, record|
          !record[0].weakref_alive?
        end
      end
    end
  end
end
