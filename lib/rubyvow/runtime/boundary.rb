# frozen_string_literal: true

require_relative "../ir/expression"
require_relative "../analysis/types"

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
      def self.from_source(source, target:, path: '<memory>')
        require_relative '../frontend/source'
        parsed = Frontend::Source.new(path, source).parse
        unless parsed.errors.empty?
          raise ArgumentError, "source contract is invalid: #{parsed.errors.map { |item| item[:code] }.join(', ')}"
        end
        method = parsed.methods.find { |item| item[:target] == target.to_s }
        raise ArgumentError, "source contract target not found: #{target}" unless method
        new(name: method[:target],
          parameters: method[:params].to_h { |item| [item[:name], item[:type]] },
          requires: method[:clauses].select { |item| item[:kind] == 'requires' }.map { |item| item[:text] },
          ensures: method[:clauses].select { |item| item[:kind] == 'ensures' }.map { |item| item[:text] },
          return_type: method[:return_type], types: method[:types] || {})
      end

      def initialize(name:, parameters:, requires:, ensures:, return_type: nil, types: {})
        @name = name.to_s.freeze
        @parameters = parameters.to_h { |key, type| [key.to_s, type.to_s] }.freeze
        @return_type = return_type&.to_s
        @types = types.to_h { |key, value| [key.to_s, value] }.freeze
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
        unless @parameters.all? { |name, type| Analysis::Types.value_matches?(type, env[name], @types) }
          raise PreconditionViolation.new("#{@name}: argument type violation", contract: @name, arguments: env)
        end
        unless @requires.all? { |expression| expression.evaluate(env) == true }
          raise PreconditionViolation.new("#{@name}: requires clause failed", contract: @name, arguments: env)
        end
        result = yield(env)
        unless @parameters.all? { |name, type| Analysis::Types.value_matches?(type, env[name], @types) }
          raise PostconditionViolation.new("#{@name}: argument refinement or collection type changed", contract: @name, arguments: env)
        end
        if @return_type && !Analysis::Types.value_matches?(@return_type, result, @types)
          raise PostconditionViolation.new("#{@name}: result type or refinement violation", contract: @name, arguments: env)
        end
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
