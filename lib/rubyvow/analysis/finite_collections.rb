# frozen_string_literal: true

require 'objspace'
require 'thread'

module RubyVow
  module Analysis
    module FiniteCollections
      # Collections retain a snapshot of their members. Only values with a
      # representation we can recursively copy are admitted; freezing an
      # arbitrary Ruby object would leave its reachable graph mutable.
      module ImmutableValue
        module_function

        @registered = ObjectSpace::WeakMap.new
        @registry_lock = Mutex.new

        def register(value)
          reject_singleton_methods!(value)
          @registry_lock.synchronize { @registered[value] = true }
        end

        def copy(value, active = {})
          return copy_finite_collection(value, active) if finite_collection?(value)
          reject_singleton_methods!(value)
          case value
          when NilClass, TrueClass, FalseClass, Integer, Float, Symbol
            value
          when String
            raise TypeError, 'String subclasses are not supported in immutable collections' unless exact_instance?(value, String)
            value.dup.freeze
          when Array
            raise TypeError, 'Array subclasses are not supported in immutable collections' unless exact_instance?(value, Array)
            copy_container(value, active) { value.map { |item| copy(item, active) }.freeze }
          when Hash
            raise TypeError, 'Hash subclasses are not supported in immutable collections' unless exact_instance?(value, Hash)
            validate_hash!(value)
            copy_container(value, active) do
              value.each_pair.each_with_object({}) do |(key, item), result|
                result[copy(key, active)] = copy(item, active)
              end.freeze
            end
          else
            raise TypeError, "unsupported mutable collection value: #{value.class}"
          end
        end

        def finite_collection?(value)
          exact_instance?(value, Sequence) || exact_instance?(value, FiniteSet) || exact_instance?(value, FiniteMap)
        end

        def copy_finite_collection(value, active)
          reject_singleton_methods!(value)
          trusted = @registry_lock.synchronize { @registered[value] == true }
          unless trusted && frozen_object?(value)
            raise TypeError, 'untrusted or mutable RubyVow collection in immutable collection'
          end
          copy_container(value, active) do
            case value
            when Sequence
              backing = value.instance_variable_get(:@values)
              validate_backing_array!(backing)
              Sequence.new(backing)
            when FiniteSet
              backing = value.instance_variable_get(:@values)
              validate_backing_array!(backing)
              FiniteSet.new(backing)
            when FiniteMap
              backing = value.instance_variable_get(:@entries)
              unless backing.instance_of?(Hash) && backing.frozen?
                raise TypeError, 'invalid RubyVow Map backing storage'
              end
              validate_hash!(backing)
              FiniteMap.new(backing)
            end
          end
        end

        def validate_backing_array!(backing)
          unless exact_instance?(backing, Array) && frozen_object?(backing)
            raise TypeError, 'invalid RubyVow collection backing storage'
          end
          reject_singleton_methods!(backing)
        end

        def validate_hash!(value)
          reject_singleton_methods!(value)
          raise TypeError, 'identity hashes are not supported in immutable collections' if value.compare_by_identity?
          raise TypeError, 'Hash default procs are not supported in immutable collections' if value.default_proc
          raise TypeError, 'Hash defaults are not supported in immutable collections' unless value.default.nil?
        end

        def reject_singleton_methods!(value)
          methods = Object.instance_method(:singleton_methods).bind_call(value, false)
          return if methods.empty?
          raise TypeError, 'singleton methods are not supported in immutable collections'
        end

        def exact_instance?(value, type)
          Object.instance_method(:instance_of?).bind_call(value, type)
        end

        def frozen_object?(value)
          Object.instance_method(:frozen?).bind_call(value)
        end

        def copy_container(value, active)
          identity = value.object_id
          raise TypeError, 'cyclic values are not supported in immutable collections' if active.key?(identity)
          active[identity] = true
          begin
            yield
          ensure
            active.delete(identity)
          end
        end
        private_class_method :register, :copy_finite_collection, :validate_backing_array!, :validate_hash!,
          :reject_singleton_methods!, :exact_instance?, :frozen_object?, :copy_container
      end

      class Sequence
        attr_reader :values
        def initialize(values)
          raise TypeError, 'Seq values must be an Array' unless Object.instance_method(:instance_of?).bind_call(values, Array)
          @values = ImmutableValue.copy(values)
          ImmutableValue.send(:register, self)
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
          unless Object.instance_method(:instance_of?).bind_call(other, Sequence) ||
              Object.instance_method(:instance_of?).bind_call(other, FiniteSet)
            raise TypeError, 'subset_of? requires Seq or Set'
          end
          other = ImmutableValue.copy(other)
          values.uniq.all? { |value| other.values.include?(value) }
        end
        def disjoint?(other)
          unless Object.instance_method(:instance_of?).bind_call(other, Sequence) ||
              Object.instance_method(:instance_of?).bind_call(other, FiniteSet)
            raise TypeError, 'disjoint? requires Seq or Set'
          end
          other = ImmutableValue.copy(other)
          values.none? { |value| other.values.include?(value) }
        end
        def append(other)
          raise TypeError, 'append requires Seq' unless Object.instance_method(:instance_of?).bind_call(other, Sequence)
          other = ImmutableValue.copy(other)
          self.class.new(values + other.values)
        end
        def to_set = FiniteSet.new(values)
        def each(&block) = values.each(&block)
        def ==(other) = eql?(other)
        def eql?(other)
          return false unless Object.instance_method(:instance_of?).bind_call(other, Sequence)
          values.eql?(ImmutableValue.copy(other).values)
        rescue TypeError
          false
        end
        def hash = [self.class, values].hash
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
          raise TypeError, 'Set values must be an Array' unless Object.instance_method(:instance_of?).bind_call(values, Array)
          @values = ImmutableValue.copy(values).uniq.freeze
          ImmutableValue.send(:register, self)
          freeze
        end
        def size = values.size
        def include?(value) = values.include?(ImmutableValue.copy(value))
        def subset_of?(other)
          unless Object.instance_method(:instance_of?).bind_call(other, FiniteSet) ||
              Object.instance_method(:instance_of?).bind_call(other, Sequence)
            raise TypeError, 'subset_of? requires Set or Seq'
          end
          other = ImmutableValue.copy(other)
          values.all? { |value| other.values.include?(value) }
        end
        def disjoint?(other)
          unless Object.instance_method(:instance_of?).bind_call(other, FiniteSet) ||
              Object.instance_method(:instance_of?).bind_call(other, Sequence)
            raise TypeError, 'disjoint? requires Set or Seq'
          end
          other = ImmutableValue.copy(other)
          values.none? { |value| other.values.include?(value) }
        end
        def forall(&predicate) = quantify(:all?, &predicate)
        def exists(&predicate) = quantify(:any?, &predicate)
        def ==(other) = eql?(other)
        def eql?(other)
          return false unless Object.instance_method(:instance_of?).bind_call(other, FiniteSet)
          candidate = ImmutableValue.copy(other)
          values.length == candidate.values.length &&
            values.all? { |value| candidate.values.any? { |item| value.eql?(item) } }
        rescue TypeError
          false
        end
        def hash = [self.class, values.length, values.sum(&:hash)].hash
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
          raise TypeError, 'Map entries must be a Hash' unless Object.instance_method(:instance_of?).bind_call(entries, Hash)
          @entries = ImmutableValue.copy(entries)
          ImmutableValue.send(:register, self)
          freeze
        end
        def keys = Sequence.new(entries.keys)
        def key?(key) = entries.key?(ImmutableValue.copy(key))
        def fetch(key)
          copied_key = ImmutableValue.copy(key)
          raise KeyError, "missing key #{key.inspect}" unless entries.key?(copied_key)
          entries.fetch(copied_key)
        end
        def ==(other) = eql?(other)
        def eql?(other)
          Object.instance_method(:instance_of?).bind_call(other, FiniteMap) && entries.eql?(ImmutableValue.copy(other).entries)
        rescue TypeError
          false
        end
        def hash = [self.class, entries].hash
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
