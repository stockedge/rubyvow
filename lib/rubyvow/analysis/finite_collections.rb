# frozen_string_literal: true

module RubyVow
  module Analysis
    module FiniteCollections
      class Sequence
        attr_reader :values
        def initialize(values)
          raise TypeError, 'Seq values must be an Array' unless values.is_a?(Array)
          @values = values.map { |v| deep_freeze(v) }.freeze
          freeze
        end
        def size = values.size
        def take(count)
          raise RangeError, 'take count must be in 0..size' unless count.is_a?(Integer) && count.between?(0, size)
          self.class.new(values.take(count))
        end
        def sum
          raise TypeError, 'sum requires an integer sequence' unless values.all? { |v| v.is_a?(Integer) }
          values.sum
        end
        def forall(&predicate) = quantify(:all?, &predicate)
        def exists(&predicate) = quantify(:any?, &predicate)
        def subset_of?(other)
          raise TypeError, 'subset_of? requires Seq' unless other.is_a?(Sequence)
          values.uniq.all? { |value| other.values.include?(value) }
        end
        def disjoint?(other)
          raise TypeError, 'disjoint? requires Seq' unless other.is_a?(Sequence)
          values.none? { |value| other.values.include?(value) }
        end
        def append(other)
          raise TypeError, 'append requires Seq' unless other.is_a?(Sequence)
          self.class.new(values + other.values)
        end
        def to_set = values.uniq.freeze
        def each(&block) = values.each(&block)
        private
        def deep_freeze(value)
          case value
          when String then value.dup.freeze
          when Array then value.map { |item| deep_freeze(item) }.freeze
          when Hash then value.to_h { |key, item| [deep_freeze(key), deep_freeze(item)] }.freeze
          else
            value.freeze if value.respond_to?(:freeze)
            value
          end
        end
        def quantify(method, &predicate)
          values.public_send(method) do |value|
            result = predicate.call(value)
            raise TypeError, 'quantifier predicate must return Bool' unless result == true || result == false
            result
          end
        end
      end

      # Restricted Prism lowering for the finite specification expressions.
      # It never dispatches arbitrary Ruby methods or evaluates source text.
      class Expression
        def initialize(source)
          parsed = Prism.parse(source)
          raise ArgumentError, parsed.errors.first.message unless parsed.success?
          body = parsed.value.statements.body
          raise ArgumentError, 'expected one finite-collection expression' unless body.length == 1
          @tree = body.first
        end

        def evaluate(environment = {}) = eval_node(@tree, environment)

        private

        def eval_node(node, env)
          case node
          when Prism::IntegerNode then node.value
          when Prism::TrueNode then true
          when Prism::FalseNode then false
          when Prism::StringNode then node.unescaped
          when Prism::LocalVariableReadNode then env.fetch(node.name.to_s)
          when Prism::ArrayNode then Sequence.new(node.elements.map { |element| eval_node(element, env) })
          when Prism::CallNode then eval_call(node, env)
          else raise ArgumentError, "unsupported finite IR node #{node.class}"
          end
        end

        def eval_call(node, env)
          if node.receiver.nil?
            name = node.name.to_s
            return env.fetch(name) if node.arguments.nil? && node.block.nil?
            args = node.arguments&.arguments || []
            return FiniteCollections.implies(eval_node(args.fetch(0), env), eval_node(args.fetch(1), env)) if name == 'implies' && args.length == 2
            return FiniteCollections.iff(eval_node(args.fetch(0), env), eval_node(args.fetch(1), env)) if name == 'iff' && args.length == 2
            return quantify(name, eval_node(args.fetch(0), env), node.block, env) if %w[forall exists].include?(name) && args.length == 1
            raise ArgumentError, "unsupported finite function #{name}"
          end
          receiver = eval_node(node.receiver, env)
          args = node.arguments&.arguments || []
          if %w[+ - * == != < <= > >= && ||].include?(node.name.to_s) && args.length == 1
            right = eval_node(args.fetch(0), env)
            return receiver.public_send(node.name, right)
          end
          case node.name.to_s
          when 'sum' then receiver.sum if args.empty? && receiver.is_a?(Sequence)
          when 'size' then receiver.size if args.empty? && receiver.is_a?(Sequence)
          when 'take' then receiver.take(eval_node(args.fetch(0), env)) if args.length == 1 && receiver.is_a?(Sequence)
          when 'to_set' then receiver.to_set if args.empty? && receiver.is_a?(Sequence)
          when 'subset_of?' then receiver.subset_of?(eval_node(args.fetch(0), env)) if args.length == 1 && receiver.is_a?(Sequence)
          when 'disjoint?' then receiver.disjoint?(eval_node(args.fetch(0), env)) if args.length == 1 && receiver.is_a?(Sequence)
          when 'keys' then receiver.keys if args.empty? && receiver.is_a?(FiniteMap)
          when 'key?' then receiver.key?(eval_node(args.fetch(0), env)) if args.length == 1 && receiver.is_a?(FiniteMap)
          when 'fetch' then receiver.fetch(eval_node(args.fetch(0), env)) if args.length == 1 && receiver.is_a?(FiniteMap)
          else raise ArgumentError, "unsupported finite operation #{node.name}"
          end
        end

        def quantify(name, sequence, block, env)
          raise TypeError, "#{name} requires Seq" unless sequence.is_a?(Sequence)
          raise ArgumentError, "#{name} requires a one-argument block" unless block.is_a?(Prism::BlockNode)
          parameter = block.parameters.parameters.requireds.fetch(0).name.to_s
          body = block.body.body.fetch(0)
          sequence.public_send(name == 'forall' ? :forall : :exists) { |value| eval_node(body, env.merge(parameter => value)) }
        end
      end

      class FiniteMap
        attr_reader :entries
        def initialize(entries)
          raise TypeError, 'Map entries must be a Hash' unless entries.is_a?(Hash)
          @entries = entries.to_h { |key, value| [key.is_a?(String) ? key.dup.freeze : key.freeze, freeze_value(value)] }.freeze
          freeze
        end
        def keys = Sequence.new(entries.keys)
        def key?(key) = entries.key?(key)
        def fetch(key)
          raise KeyError, "missing key #{key.inspect}" unless key?(key)
          entries.fetch(key)
        end
        private
        def freeze_value(value)
          case value
          when String then value.dup.freeze
          when Array then value.map { |item| freeze_value(item) }.freeze
          when Hash then value.to_h { |key, item| [key.freeze, freeze_value(item)] }.freeze
          else
            value.freeze if value.respond_to?(:freeze)
            value
          end
        end
      end

      module_function

      def lean_sum_append_source
        <<~LEAN
          import Std
          set_option autoImplicit false
          def rubyvowSum : List Int → Int
            | [] => 0
            | x :: rest => x + rubyvowSum rest
          theorem rubyvow_sum_append (xs ys : List Int) : rubyvowSum (xs ++ ys) = rubyvowSum xs + rubyvowSum ys := by
            induction xs with
            | nil => simp [rubyvowSum]
            | cons x rest ih => simp [rubyvowSum, ih, Int.add_assoc]
        LEAN
      end

      def deduplicating_sum(values)
        values.uniq.sum
      end

      def implies(left, right)
        raise TypeError, 'implies expects Bool values' unless [true, false].include?(left) && [true, false].include?(right)
        !left || right
      end

      def iff(left, right)
        raise TypeError, 'iff expects Bool values' unless [true, false].include?(left) && [true, false].include?(right)
        left == right
      end
    end
  end
end
