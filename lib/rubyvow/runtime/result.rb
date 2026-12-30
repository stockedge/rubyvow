# frozen_string_literal: true

module RubyVow
  module Runtime
    module Result
      class Ok
        attr_reader :value
        def initialize(value) = (@value = value; freeze)
      end

      class Err
        attr_reader :error
        def initialize(error) = (@error = error; freeze)
      end

      class Some
        attr_reader :value
        def initialize(value) = (@value = value; freeze)
      end

      class None
        INSTANCE = new.freeze
        private_class_method :new
        def self.instance = INSTANCE
      end

      module_function

      def attempt(error_class = StandardError)
        validate_error_class!(error_class)
        begin
          Ok.new(yield)
        rescue error_class => error
          Err.new(error)
        end
      end

      def unwrap!(result)
        return result.value if result.is_a?(Ok)
        raise result.error if result.is_a?(Err)
        raise ArgumentError, "expected Result::Ok or Result::Err"
      end

      def or_else(result)
        return result.value if result.is_a?(Ok)
        return result.value if result.is_a?(Some)
        return yield(result.error) if result.is_a?(Err)
        return yield if result.is_a?(None)
        raise ArgumentError, "expected Result/Option value"
      end

      def discard_error(result, reason:)
        raise ArgumentError, "reason must be a non-empty String" unless reason.is_a?(String) && !reason.empty?
        raise ArgumentError, "expected Result::Err" unless result.is_a?(Err)
        reason
      end

      def validate_error_class!(klass)
        unless klass.is_a?(Class) && klass <= StandardError
          raise ArgumentError, "attempt requires a StandardError class"
        end
      end
      private_class_method :validate_error_class!
    end
  end
end
