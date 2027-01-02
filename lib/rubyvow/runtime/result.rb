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

      def attempt(error_class = StandardError, &block)
        validate_error_class!(error_class)
        raise ArgumentError, "attempt requires a block" unless block
        begin
          Ok.new(block.call)
        rescue Exception => error
          raise unless exception_class_descends_from?(error, error_class)
          Err.new(error)
        end
      end

      def unwrap!(result)
        return result.value if result.is_a?(Ok)
        if result.is_a?(Err)
          raise result.error if result.error.is_a?(Exception)
          raise ArgumentError, "Err value is not an Exception and cannot be unwrapped"
        end
        raise ArgumentError, "expected Result::Ok or Result::Err"
      end

      def or_else(result)
        return result.value if result.is_a?(Ok)
        return result.value if result.is_a?(Some)
        if result.is_a?(Err)
          raise ArgumentError, "or_else requires a fallback block for Err" unless block_given?
          return yield(result.error)
        end
        if result.is_a?(None)
          raise ArgumentError, "or_else requires a fallback block for None" unless block_given?
          return yield
        end
        raise ArgumentError, "expected Result/Option value"
      end

      def discard_error(result, positional_reason = nil, reason: nil)
        if !positional_reason.nil? && !reason.nil?
          raise ArgumentError, "provide discard_error reason once"
        end
        reason = positional_reason unless positional_reason.nil?
        raise ArgumentError, "reason must be a non-empty String" unless reason.is_a?(String) && !reason.strip.empty?
        raise ArgumentError, "expected Result::Err" unless result.is_a?(Err)
        reason
      end

      def validate_error_class!(klass)
        unless Object.instance_method(:is_a?).bind_call(klass, Class) &&
            Module.instance_method(:ancestors).bind_call(klass).any? do |ancestor|
              BasicObject.instance_method(:equal?).bind_call(ancestor, StandardError)
            end
          raise ArgumentError, "attempt requires a StandardError class"
        end
      end
      private_class_method :validate_error_class!

      def exception_class_descends_from?(exception, error_class)
        actual_class = Object.instance_method(:class).bind_call(exception)
        Module.instance_method(:ancestors).bind_call(actual_class).any? do |ancestor|
          BasicObject.instance_method(:equal?).bind_call(ancestor, error_class)
        end
      end
      private_class_method :exception_class_descends_from?
    end
  end
end
