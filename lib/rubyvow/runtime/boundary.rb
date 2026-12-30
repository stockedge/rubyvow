# frozen_string_literal: true

require_relative "../ir/expression"

module RubyVow
  module Runtime
    class BoundaryViolation < StandardError
      attr_reader :contract, :arguments

      def initialize(message, contract:, arguments:)
        @contract = contract
        @arguments = arguments.freeze
        super(message)
      end
    end

    class PreconditionViolation < BoundaryViolation; end
    class PostconditionViolation < BoundaryViolation; end

    # Explicit wrapper for already-lowered contracts. Contract text is parsed
    # into the restricted IR and never evaluated as Ruby source.
    class BoundaryMonitor
      def initialize(name:, parameters:, requires:, ensures:)
        @name = name.to_s.freeze
        @parameters = parameters.to_h { |key, type| [key.to_s, type.to_s] }.freeze
        @requires = Array(requires).map { |text| IR::Expression.new(text) }.freeze
        @ensures = Array(ensures).map do |text|
          IR::Expression.new(text.gsub(/\bresult\b/, "result"))
        end.freeze
      end

      def call(arguments)
        unless arguments.is_a?(Hash)
          raise PreconditionViolation.new("#{@name}: arguments must be a Hash", contract: @name, arguments: {})
        end
        env = arguments.to_h { |key, value| [key.to_s, value] }
        unless env.keys.sort == @parameters.keys.sort
          raise PreconditionViolation.new("#{@name}: argument names do not match the contract", contract: @name, arguments: env)
        end
        unless @parameters.all? { |name, type| type == "Integer" && env[name].is_a?(Integer) }
          raise PreconditionViolation.new("#{@name}: argument type violation", contract: @name, arguments: env)
        end
        unless @requires.all? { |expression| expression.evaluate(env) == true }
          raise PreconditionViolation.new("#{@name}: requires clause failed", contract: @name, arguments: env)
        end
        result = yield(env)
        post_env = env.merge("result" => result)
        unless @ensures.all? { |expression| expression.evaluate(post_env) == true }
          raise PostconditionViolation.new("#{@name}: ensures clause failed", contract: @name, arguments: env)
        end
        result
      rescue IR::ParseError => error
        raise BoundaryViolation.new("#{@name}: unsupported boundary contract: #{error.message}", contract: @name, arguments: env || {})
      end
    end
  end
end
