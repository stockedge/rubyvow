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
          raise TypeError, 'subset_of? requires Seq or Set' unless other.is_a?(Sequence) || other.is_a?(FiniteSet)
          values.uniq.all? { |value| other.values.include?(value) }
        end
        def disjoint?(other)
          raise TypeError, 'disjoint? requires Seq or Set' unless other.is_a?(Sequence) || other.is_a?(FiniteSet)
          values.none? { |value| other.values.include?(value) }
        end
        def append(other)
          raise TypeError, 'append requires Seq' unless other.is_a?(Sequence)
          self.class.new(values + other.values)
        end
        def to_set = FiniteSet.new(values)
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
          raise ArgumentError, 'quantifier predicate is required' unless predicate
          values.public_send(method) do |value|
            result = predicate.call(value)
            raise TypeError, 'quantifier predicate must return Bool' unless result == true || result == false
            result
          end
        end
      end

      class FiniteSet
        attr_reader :values
        def initialize(values)
          raise TypeError, 'Set values must be an Array' unless values.is_a?(Array)
          @values = values.map { |value| deep_freeze(value) }.uniq.freeze
          freeze
        end
        def size = values.size
        def include?(value) = values.include?(value)
        def subset_of?(other)
          raise TypeError, 'subset_of? requires Set or Seq' unless other.is_a?(FiniteSet) || other.is_a?(Sequence)
          values.all? { |value| other.values.include?(value) }
        end
        def disjoint?(other)
          raise TypeError, 'disjoint? requires Set or Seq' unless other.is_a?(FiniteSet) || other.is_a?(Sequence)
          values.none? { |value| other.values.include?(value) }
        end
        def forall(&predicate) = quantify(:all?, &predicate)
        def exists(&predicate) = quantify(:any?, &predicate)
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
          raise ArgumentError, 'quantifier predicate is required' unless predicate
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
          when Prism::HashNode
            FiniteMap.new(node.elements.to_h { |entry| [eval_node(entry.key, env), eval_node(entry.value, env)] })
          when Prism::AndNode
            left = boolean_value(eval_node(node.left, env), 'and')
            left ? boolean_value(eval_node(node.right, env), 'and') : false
          when Prism::OrNode
            left = boolean_value(eval_node(node.left, env), 'or')
            left ? true : boolean_value(eval_node(node.right, env), 'or')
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
          return !boolean_value(receiver, 'not') if node.name == :! && args.empty?
          if %w[+ - * == != < <= > >= && ||].include?(node.name.to_s) && args.length == 1
            right = eval_node(args.fetch(0), env)
            return receiver.public_send(node.name, right)
          end
          case node.name.to_s
          when 'sum' then receiver.sum if args.empty? && receiver.is_a?(Sequence)
          when 'size' then receiver.size if args.empty? && (receiver.is_a?(Sequence) || receiver.is_a?(FiniteSet))
          when 'take' then receiver.take(eval_node(args.fetch(0), env)) if args.length == 1 && receiver.is_a?(Sequence)
          when 'to_set' then receiver.to_set if args.empty? && receiver.is_a?(Sequence)
          when 'include?' then receiver.include?(eval_node(args.fetch(0), env)) if args.length == 1 && receiver.is_a?(FiniteSet)
          when 'subset_of?' then receiver.subset_of?(eval_node(args.fetch(0), env)) if args.length == 1 && (receiver.is_a?(Sequence) || receiver.is_a?(FiniteSet))
          when 'disjoint?' then receiver.disjoint?(eval_node(args.fetch(0), env)) if args.length == 1 && (receiver.is_a?(Sequence) || receiver.is_a?(FiniteSet))
          when 'keys' then receiver.keys if args.empty? && receiver.is_a?(FiniteMap)
          when 'key?' then receiver.key?(eval_node(args.fetch(0), env)) if args.length == 1 && receiver.is_a?(FiniteMap)
          when 'fetch' then receiver.fetch(eval_node(args.fetch(0), env)) if args.length == 1 && receiver.is_a?(FiniteMap)
          else raise ArgumentError, "unsupported finite operation #{node.name}"
          end
        end

        def quantify(name, sequence, block, env)
          raise TypeError, "#{name} requires Seq or Set" unless sequence.is_a?(Sequence) || sequence.is_a?(FiniteSet)
          raise ArgumentError, "#{name} requires a one-argument block" unless block.is_a?(Prism::BlockNode)
          parameters = block.parameters&.parameters
          unless parameters && parameters.requireds.length == 1 && parameters.optionals.empty? &&
              parameters.rest.nil? && parameters.posts.empty? && parameters.keywords.empty? &&
              parameters.keyword_rest.nil? && parameters.block.nil?
            raise ArgumentError, "#{name} requires exactly one required block parameter"
          end
          statements = block.body&.body || []
          raise ArgumentError, "#{name} block must contain one expression" unless statements.length == 1
          parameter = parameters.requireds.fetch(0).name.to_s
          body = statements.fetch(0)
          sequence.public_send(name == 'forall' ? :forall : :exists) { |value| eval_node(body, env.merge(parameter => value)) }
        end

        def lean_quantifier_source(expected:)
          raise TypeError, 'quantifier expectation must be Bool' unless expected == true || expected == false
          node = @tree
          unless node.is_a?(Prism::CallNode) && node.receiver.nil? && %w[forall exists].include?(node.name.to_s) &&
              node.arguments&.arguments&.length == 1 && node.arguments.arguments.first.is_a?(Prism::ArrayNode)
            raise ArgumentError, 'Lean quantifier proof requires forall/exists over an integer array literal'
          end
          values = node.arguments.arguments.first.elements
          unless values.all? { |value| value.is_a?(Prism::IntegerNode) }
            raise ArgumentError, 'Lean quantifier proof currently supports integer sequence literals only'
          end
          block = node.block
          parameters = block&.parameters&.parameters
          unless block.is_a?(Prism::BlockNode) && parameters && parameters.requireds.length == 1 &&
              parameters.optionals.empty? && parameters.rest.nil? && parameters.posts.empty? &&
              parameters.keywords.empty? && parameters.keyword_rest.nil? && parameters.block.nil?
            raise ArgumentError, 'Lean quantifier proof requires exactly one required block parameter'
          end
          body = block.body&.body || []
          raise ArgumentError, 'Lean quantifier proof requires one block expression' unless body.length == 1
          predicate = lean_predicate(body.fetch(0), parameters.requireds.fetch(0).name.to_s)
          operation = node.name.to_s == 'forall' ? 'rubyvowForall' : 'rubyvowExists'
          expected_text = expected ? 'true' : 'false'
          list_text = values.map { |value| value.value.to_s }.join(', ')
          <<~LEAN
            import Std
            set_option autoImplicit false
            def rubyvowForall (values : List Int) (predicate : Int → Bool) : Bool :=
              match values with
              | [] => true
              | value :: rest => predicate value && rubyvowForall rest predicate
            def rubyvowExists (values : List Int) (predicate : Int → Bool) : Bool :=
              match values with
              | [] => false
              | value :: rest => predicate value || rubyvowExists rest predicate
            theorem rubyvow_forall_spec (values : List Int) (predicate : Int → Bool) :
                rubyvowForall values predicate = true ↔ ∀ value, value ∈ values → predicate value = true := by
              induction values with
              | nil => simp [rubyvowForall]
              | cons head tail ih =>
                simp only [rubyvowForall, Bool.and_eq_true, List.mem_cons]
                constructor
                · intro both value present
                  rcases present with atHead | inTail
                  · subst value
                    exact both.1
                  · exact (ih.mp both.2) value inTail
                · intro allValues
                  constructor
                  · exact allValues head (by simp)
                  · apply ih.mpr
                    intro value inTail
                    exact allValues value (by simp [inTail])
            theorem rubyvow_exists_spec (values : List Int) (predicate : Int → Bool) :
                rubyvowExists values predicate = true ↔ ∃ value, value ∈ values ∧ predicate value = true := by
              induction values with
              | nil => simp [rubyvowExists]
              | cons head tail ih =>
                simp only [rubyvowExists, Bool.or_eq_true, List.mem_cons]
                constructor
                · intro found
                  rcases found with atHead | inTail
                  · exact ⟨head, Or.inl rfl, atHead⟩
                  · rcases ih.mp inTail with ⟨value, present, holds⟩
                    exact ⟨value, Or.inr present, holds⟩
                · intro found
                  rcases found with ⟨value, present, holds⟩
                  rcases present with atHead | inTail
                  · subst value
                    exact Or.inl holds
                  · exact Or.inr (ih.mpr ⟨value, inTail, holds⟩)
            theorem rubyvow_forall_empty (predicate : Int → Bool) : rubyvowForall [] predicate = true := by
              rfl
            theorem rubyvow_exists_empty (predicate : Int → Bool) : rubyvowExists [] predicate = false := by
              rfl
            def rubyvowSourceValues : List Int := [#{list_text}]
            def rubyvowSourcePredicate (x : Int) : Bool := #{predicate}
            theorem rubyvow_source_quantifier :
                #{operation} rubyvowSourceValues rubyvowSourcePredicate = #{expected_text} := by
              decide
          LEAN
        end

        def lean_predicate(node, parameter)
          case node
          when Prism::IntegerNode then node.value.to_s
          when Prism::TrueNode then 'true'
          when Prism::FalseNode then 'false'
          when Prism::LocalVariableReadNode
            raise ArgumentError, 'quantifier body may only read its bound parameter' unless node.name.to_s == parameter
            'x'
          when Prism::AndNode
            "(#{lean_predicate(node.left, parameter)} && #{lean_predicate(node.right, parameter)})"
          when Prism::OrNode
            "(#{lean_predicate(node.left, parameter)} || #{lean_predicate(node.right, parameter)})"
          when Prism::CallNode
            if node.name == :! && node.receiver && node.arguments.nil?
              "(!#{lean_predicate(node.receiver, parameter)})"
            elsif node.receiver && node.arguments&.arguments&.length == 1
              operator = node.name.to_s
              unless %w[+ - * == != < <= > >=].include?(operator)
                raise ArgumentError, "unsupported Lean quantifier operator #{operator}"
              end
              "(#{lean_predicate(node.receiver, parameter)} #{operator} #{lean_predicate(node.arguments.arguments.first, parameter)})"
            else
              raise ArgumentError, 'unsupported Lean quantifier expression'
            end
          else
            raise ArgumentError, "unsupported Lean quantifier node #{node.class}"
          end
        end

        def boolean_value(value, operator)
          return value if value == true || value == false
          raise TypeError, "#{operator} expects Bool values"
        end
        public :lean_quantifier_source
      end

      class FiniteMap
        attr_reader :entries
        def initialize(entries)
          raise TypeError, 'Map entries must be a Hash' unless entries.is_a?(Hash)
          @entries = entries.to_h { |key, value| [freeze_value(key), freeze_value(value)] }.freeze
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
