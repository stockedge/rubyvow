# frozen_string_literal: true

module RubyVow
  module Runtime
    class MissingService < StandardError; end
    class ServiceContractError < StandardError; end

    # Scoped service bindings are keyed by both Thread and Fiber. Values are
    # restored in ensure, including when the provided block raises. Bindings
    # intentionally do not propagate to a new Fiber or Thread.
    module Services
      @lock = Mutex.new
      @frames = {}

      class << self
        def provide(bindings)
          raise ArgumentError, "bindings must be a Hash" unless bindings.is_a?(Hash)
          normalized = bindings.each_with_object({}) do |(name, implementation), out|
            key = normalize_name(name)
            raise ArgumentError, "provider for #{key} must be a Class or Module" unless implementation.is_a?(Module)
            out[key] = implementation
          end
          key = execution_key
          @lock.synchronize { (@frames[key] ||= []) << normalized }
          yield
        ensure
          if key
            @lock.synchronize do
              stack = @frames[key]
              stack&.pop
              @frames.delete(key) if stack&.empty?
            end
          end
        end

        def resolve(service)
          key = normalize_name(service)
          frame = @lock.synchronize do
            stack = @frames[execution_key]
            stack&.reverse_each&.find { |scope| scope.key?(key) }&.fetch(key)
          end
          raise MissingService, "no provider for service #{key}" unless frame
          frame
        end

        def call(service, operation, *args, **kwargs, &block)
          provider = resolve(service)
          method = operation.to_sym
          unless provider.respond_to?(method)
            raise ServiceContractError, "#{provider} does not provide #{method} for #{normalize_name(service)}"
          end
          kwargs.empty? ? provider.public_send(method, *args, &block) : provider.public_send(method, *args, **kwargs, &block)
        end

        private

        def normalize_name(value)
          name = value.respond_to?(:name) ? value.name : value.to_s
          raise ArgumentError, "service name must be fully qualified" unless name.is_a?(String) && name.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
          name
        end

        def execution_key = [Thread.current, Fiber.current]
      end
    end
  end
end
