# frozen_string_literal: true

require 'objspace'
require 'thread'
require 'digest'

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
          @source = source
          parsed = Prism.parse(source)
          raise ArgumentError, parsed.errors.first.message unless parsed.success?
          body = parsed.value.statements.body
          raise ArgumentError, 'expected one finite-collection expression' unless body.length == 1
          @tree = body.first
        end

        def evaluate(environment = {}) = eval_node(@tree, environment)

        # Produces a proof only for a literal finite Map and a supported literal
        # fetch key. Dynamic maps, computed keys, and unknown Ruby syntax remain
        # UNKNOWN. The theorem is bound to these exact source bytes.
        def fetch_domain_report(lean_checker:, expected_source_digest: nil)
          source_digest = Digest::SHA256.hexdigest(@source.b)
          if expected_source_digest && expected_source_digest != source_digest
            return fetch_domain_result('STALE', source_digest,
              errors: [{ 'code' => 'FETCH_DOMAIN_SOURCE_STALE', 'message' => 'source digest differs from the requested evidence digest' }])
          end

          call = @tree
          unless call.is_a?(Prism::CallNode) && call.name == :fetch && call.receiver.is_a?(Prism::HashNode) &&
              call.arguments&.arguments&.length == 1 && call.block.nil? &&
              (!call.call_operator_loc || @source.byteslice(call.call_operator_loc.start_offset, call.call_operator_loc.length) == '.')
            return fetch_domain_result('UNKNOWN', source_digest,
              errors: [{ 'code' => 'FETCH_DOMAIN_UNSUPPORTED', 'message' => 'fetch proof requires a direct literal Map.fetch(literal_key) expression' }])
          end

          entries = call.receiver.elements
          unless entries.all? { |entry| entry.is_a?(Prism::AssocNode) }
            return fetch_domain_result('UNKNOWN', source_digest,
              errors: [{ 'code' => 'FETCH_DOMAIN_UNSUPPORTED', 'message' => 'Map literal must contain only explicit key/value entries' }])
          end
          keys = entries.map { |entry| fetch_key_token(entry.key) }
          requested_key = fetch_key_token(call.arguments.arguments.first)
          if keys.any?(&:nil?) || requested_key.nil?
            return fetch_domain_result('UNKNOWN', source_digest,
              errors: [{ 'code' => 'FETCH_DOMAIN_UNSUPPORTED', 'message' => 'Map keys and fetch key must be supported immutable literals' }])
          end

          proof_source = fetch_domain_lean_source(keys, requested_key)
          common = { 'scope' => 'source-derived literal Map key-domain membership',
            'complete' => false, 'source_digest' => source_digest,
            'domain_keys' => keys, 'fetch_key' => requested_key,
            'proof_source' => proof_source }
          unless keys.include?(requested_key)
            return common.merge('status' => 'REFUTED',
              'counterexample' => { 'fetch_key' => requested_key, 'domain_keys' => keys },
              'reason_codes' => ['FETCH_KEY_ABSENT'], 'errors' => [])
          end

          unless defined?(RubyVow::Verification::Lean) &&
              Object.instance_method(:instance_of?).bind_call(lean_checker, RubyVow::Verification::Lean) &&
              Object.instance_method(:singleton_methods).bind_call(lean_checker, false).empty?
            return common.merge('status' => 'UNKNOWN', 'reason_codes' => ['FETCH_DOMAIN_CHECKER_UNTRUSTED'],
              'errors' => [{ 'code' => 'FETCH_DOMAIN_CHECKER_UNTRUSTED', 'message' => 'fetch-domain proof requires the unmodified RubyVow Lean checker' }])
          end
          checked = lean_checker.check(proof_source)
          used_axioms = checked[:used_axioms] || []
          approved_axioms = RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES.keys
          if checked[:valid] && (used_axioms - approved_axioms).empty?
            common.merge('status' => 'PROVED', 'complete' => true,
              'backend' => 'lean', 'assurance' => 'kernel_checked',
              'used_axioms' => used_axioms, 'approved_axioms' => approved_axioms, 'errors' => [])
          else
            common.merge('status' => 'UNKNOWN', 'reason_codes' => ['FETCH_DOMAIN_LEAN_UNAVAILABLE_OR_REJECTED'],
              'errors' => [{ 'code' => 'FETCH_DOMAIN_LEAN_CHECK_FAILED', 'message' => checked[:output].to_s }])
          end
        rescue StandardError => error
          fetch_domain_result('UNKNOWN', Digest::SHA256.hexdigest(@source.to_s.b),
            errors: [{ 'code' => 'FETCH_DOMAIN_ANALYSIS_FAILED', 'message' => "#{error.class}: #{error.message}" }])
        end

        def replay_fetch_domain_report(source, report, lean_checker:)
          current_digest = Digest::SHA256.hexdigest(source.to_s.b)
          unless Object.instance_method(:instance_of?).bind_call(report, Hash) &&
              Object.instance_method(:singleton_methods).bind_call(report, false).empty? &&
              report.default_proc.nil? && report.default.nil? &&
              report['source_digest'] == current_digest
            return fetch_domain_result('STALE', current_digest,
              errors: [{ 'code' => 'FETCH_DOMAIN_SOURCE_STALE', 'message' => 'fetch-domain evidence does not match current source bytes' }])
          end
          current = self.class.new(source).fetch_domain_report(lean_checker: lean_checker,
            expected_source_digest: current_digest)
          binding_fields = %w[scope complete source_digest domain_keys fetch_key proof_source status]
          unless binding_fields.all? { |field| report[field] == current[field] }
            return fetch_domain_result('STALE', current_digest,
              errors: [{ 'code' => 'FETCH_DOMAIN_EVIDENCE_MISMATCH', 'message' => 'fetch-domain evidence fields do not match source-derived replay' }])
          end
          current
        end

        private

        def fetch_key_token(node)
          case node
          when Prism::IntegerNode then "i:#{node.value}"
          when Prism::FloatNode
            value = node.value
            return nil unless value.finite?
            "f:#{value.zero? ? '0' : value.to_s}"
          when Prism::StringNode then "s:#{node.unescaped.b.unpack1('H*')}"
          when Prism::SymbolNode then "y:#{node.unescaped.b.unpack1('H*')}"
          when Prism::TrueNode then 'b:true'
          when Prism::FalseNode then 'b:false'
          when Prism::NilNode then 'n:nil'
          when Prism::ArrayNode
            tokens = node.elements.map { |element| fetch_key_token(element) }
            return nil if tokens.any?(&:nil?)
            "q:[#{tokens.map { |token| framed_token(token) }.join}]"
          when Prism::HashNode
            return nil unless node.elements.all? { |entry| entry.is_a?(Prism::AssocNode) }
            pairs = node.elements.map do |entry|
              key = fetch_key_token(entry.key)
              value = fetch_key_token(entry.value)
              return nil unless key && value
              [key, value]
            end
            return nil unless pairs.map(&:first).uniq.length == pairs.length
            "m:{#{pairs.sort.map { |key, value| framed_token(key) + framed_token(value) }.join}}"
          when Prism::CallNode
            if node.name == :to_set && node.receiver.is_a?(Prism::ArrayNode) && node.arguments.nil? && node.block.nil?
              tokens = node.receiver.elements.map { |element| fetch_key_token(element) }
              return nil if tokens.any?(&:nil?)
              "t:{#{tokens.uniq.sort.map { |token| framed_token(token) }.join}}"
            end
          end
        end

        def framed_token(token) = "#{token.bytesize}:#{token}"

        def fetch_domain_lean_source(keys, requested_key)
          encoded_keys = keys.map { |key| lean_codepoints(key) }.join(', ')
          key = lean_codepoints(requested_key)
          <<~LEAN
            import Std
            set_option autoImplicit false
            def rubyvowMapDomain : List (List Nat) := [#{encoded_keys}]
            def rubyvowFetchKey : List Nat := #{key}
            theorem rubyvow_fetch_key_in_domain : rubyvowFetchKey ∈ rubyvowMapDomain := by decide
          LEAN
        end

        def lean_codepoints(value) = "[#{value.b.bytes.join(', ')}]"

        def fetch_domain_result(status, source_digest, errors:)
          { 'schema' => 1, 'status' => status,
            'scope' => 'source-derived literal Map key-domain membership',
            'complete' => false, 'source_digest' => source_digest,
            'reason_codes' => status == 'UNKNOWN' ? ['FETCH_DOMAIN_UNSUPPORTED'] : [],
            'errors' => errors }
        end

        private

        def eval_node(node, env)
          case node
          when Prism::IntegerNode then node.value
          when Prism::FloatNode then node.value
          when Prism::TrueNode then true
          when Prism::FalseNode then false
          when Prism::StringNode then node.unescaped
          when Prism::SymbolNode then node.unescaped.to_sym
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
              node.arguments&.arguments&.length == 1
            raise ArgumentError, 'Lean quantifier proof requires forall/exists over a literal finite sequence or set'
          end
          values_node = node.arguments.arguments.first
          as_set = values_node.is_a?(Prism::CallNode) && values_node.name == :to_set &&
            values_node.receiver.is_a?(Prism::ArrayNode) && values_node.arguments.nil? && values_node.block.nil?
          values_node = values_node.receiver if as_set
          unless values_node.is_a?(Prism::ArrayNode)
            raise ArgumentError, 'Lean quantifier proof requires a literal Array or Array.to_set domain'
          end
          values = values_node.elements
          types = values.map { |value| quantifier_literal_type(value) }
          raise ArgumentError, 'quantifier values must be supported immutable literals of one type' if types.any?(&:nil?) || types.uniq.length > 1
          element_type = types.first || 'Int'
          block = node.block
          parameters = block&.parameters&.parameters
          unless block.is_a?(Prism::BlockNode) && parameters && parameters.requireds.length == 1 &&
              parameters.optionals.empty? && parameters.rest.nil? && parameters.posts.empty? &&
              parameters.keywords.empty? && parameters.keyword_rest.nil? && parameters.block.nil?
            raise ArgumentError, 'Lean quantifier proof requires exactly one required block parameter'
          end
          body = block.body&.body || []
          raise ArgumentError, 'Lean quantifier proof requires one block expression' unless body.length == 1
          predicate = lean_predicate(body.fetch(0), parameters.requireds.fetch(0).name.to_s, element_type)
          operation = node.name.to_s == 'forall' ? 'rubyvowForall' : 'rubyvowExists'
          expected_text = expected ? 'true' : 'false'
          list_text = values.map { |value| lean_quantifier_literal(value, element_type) }.join(', ')
          source_values = "[#{list_text}]"
          source_values = "rubyvowFiniteSet #{element_type} #{source_values}" if as_set
          <<~LEAN
            import Std
            set_option autoImplicit false
            universe u
            inductive RubyVowSymbol where
              | ofString : String → RubyVowSymbol
              deriving DecidableEq, Repr
            def rubyvowFiniteSet (α : Type u) [DecidableEq α] (values : List α) : List α := values.eraseDups
            def rubyvowForall (α : Type u) (values : List α) (predicate : α → Bool) : Bool :=
              match values with
              | [] => true
              | value :: rest => predicate value && rubyvowForall α rest predicate
            def rubyvowExists (α : Type u) (values : List α) (predicate : α → Bool) : Bool :=
              match values with
              | [] => false
              | value :: rest => predicate value || rubyvowExists α rest predicate
            theorem rubyvow_forall_spec (α : Type u) (values : List α) (predicate : α → Bool) :
                rubyvowForall α values predicate = true ↔ ∀ value, value ∈ values → predicate value = true := by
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
            theorem rubyvow_exists_spec (α : Type u) (values : List α) (predicate : α → Bool) :
                rubyvowExists α values predicate = true ↔ ∃ value, value ∈ values ∧ predicate value = true := by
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
            theorem rubyvow_forall_empty (α : Type u) (predicate : α → Bool) : rubyvowForall α [] predicate = true := by
              rfl
            theorem rubyvow_exists_empty (α : Type u) (predicate : α → Bool) : rubyvowExists α [] predicate = false := by
              rfl
            def rubyvowSourceValues : List #{element_type} := #{source_values}
            def rubyvowSourcePredicate (x : #{element_type}) : Bool := #{predicate}
            theorem rubyvow_source_quantifier :
                #{operation} #{element_type} rubyvowSourceValues rubyvowSourcePredicate = #{expected_text} := by
              decide
          LEAN
        end

        def quantifier_literal_type(node)
          case node
          when Prism::IntegerNode then 'Int'
          when Prism::TrueNode, Prism::FalseNode then 'Bool'
          when Prism::StringNode then 'String'
          when Prism::SymbolNode then 'RubyVowSymbol'
          end
        end

        def lean_quantifier_literal(node, type)
          case node
          when Prism::IntegerNode then node.value.to_s
          when Prism::TrueNode then 'true'
          when Prism::FalseNode then 'false'
          when Prism::StringNode then lean_string(node.unescaped)
          when Prism::SymbolNode then "RubyVowSymbol.ofString (#{lean_string(node.unescaped)})"
          else raise ArgumentError, "unsupported #{type} quantifier literal"
          end
        end

        def lean_string(value)
          "String.ofList [#{value.codepoints.map { |point| "Char.ofNat #{point}" }.join(', ')}]"
        end

        def lean_predicate(node, parameter, element_type)
          case node
          when Prism::IntegerNode
            raise ArgumentError, 'quantifier literal type does not match its domain' unless element_type == 'Int'
            node.value.to_s
          when Prism::TrueNode, Prism::FalseNode
            raise ArgumentError, 'quantifier literal type does not match its domain' unless element_type == 'Bool'
            node.is_a?(Prism::TrueNode) ? 'true' : 'false'
          when Prism::StringNode
            raise ArgumentError, 'quantifier literal type does not match its domain' unless element_type == 'String'
            lean_string(node.unescaped)
          when Prism::SymbolNode
            raise ArgumentError, 'quantifier literal type does not match its domain' unless element_type == 'RubyVowSymbol'
            "RubyVowSymbol.ofString (#{lean_string(node.unescaped)})"
          when Prism::LocalVariableReadNode
            raise ArgumentError, 'quantifier body may only read its bound parameter' unless node.name.to_s == parameter
            'x'
          when Prism::AndNode
            "(#{lean_predicate(node.left, parameter, element_type)} && #{lean_predicate(node.right, parameter, element_type)})"
          when Prism::OrNode
            "(#{lean_predicate(node.left, parameter, element_type)} || #{lean_predicate(node.right, parameter, element_type)})"
          when Prism::CallNode
            if node.name == :! && node.receiver && node.arguments.nil?
              "(!#{lean_predicate(node.receiver, parameter, element_type)})"
            elsif node.receiver && node.arguments&.arguments&.length == 1
              operator = node.name.to_s
              supported = element_type == 'Int' ? %w[+ - * == != < <= > >=] : %w[== !=]
              unless supported.include?(operator)
                raise ArgumentError, "unsupported Lean quantifier operator #{operator}"
              end
              "(#{lean_predicate(node.receiver, parameter, element_type)} #{operator} #{lean_predicate(node.arguments.arguments.first, parameter, element_type)})"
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
        public :lean_quantifier_source, :fetch_domain_report, :replay_fetch_domain_report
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
