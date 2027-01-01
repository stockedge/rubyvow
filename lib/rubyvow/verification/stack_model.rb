# frozen_string_literal: true

require 'digest'
require_relative 'generic_service'

module RubyVow
  module Verification
    # RV35 proof adapter for the deliberately small generic Stack[T] grammar.
    # It checks the complete class text, independently parses each primitive
    # implementation body with Prism, and proves the abstract Seq laws in Lean.
    class StackModel
      PUSH_POST = 'ensures model.items == old(model.items).append(value)'
      POP_RESULT = 'ensures result == old(model.items).last'
      POP_MODEL = 'ensures model.items == old(model.items).drop_last'

      class RuntimeStack
        def initialize
          @items = []
        end

        def model
          Analysis::FiniteCollections::Sequence.new(@items.dup)
        end

        def push(value)
          old_model = model
          @items.push(value)
          expected = old_model.values + [value]
          raise 'push/model mismatch' unless model.values == expected
          nil
        end

        def pop
          raise IndexError, 'pop from empty Stack' if @items.empty?
          old_model = model
          value = @items.pop
          expected = old_model.values.take(old_model.size - 1)
          raise 'pop/model mismatch' unless model.values == expected
          value
        end
      end

      # Distinct linked representation; the model reverses head-to-tail
      # traversal so the head denotes the abstract sequence's last element.
      class LinkedRuntimeStack
        Node = Struct.new(:value, :next)

        def initialize
          @head = nil
        end

        def model
          values = []
          node = @head
          while node
            values << node.value
            node = node.next
          end
          Analysis::FiniteCollections::Sequence.new(values.reverse)
        end

        def push(value)
          old_values = model.values
          @head = Node.new(value, @head)
          raise 'linked push/model mismatch' unless model.values == old_values + [value]
          nil
        end

        def pop
          raise IndexError, 'pop from empty Stack' unless @head
          old_values = model.values
          value = @head.value
          @head = @head.next
          raise 'linked pop/model mismatch' unless model.values == old_values.take(old_values.length - 1)
          value
        end
      end

      def check(source, instantiations: [])
        marker = Frontend::Source.version_marker(source)
        dialect_level = marker && Frontend::Source::DIALECT_LEVEL[marker[:version]]
        return failure('STACK_MODEL_DIALECT', 'Stack model contracts require RubyVow dialect 2.0') unless dialect_level && dialect_level >= Frontend::Source::DIALECT_LEVEL.fetch('2.0')

        lines = source.lines.map(&:strip).drop_while { |line| line.empty? || line.start_with?('#') }
        lines = lines.reverse.drop_while(&:empty?).reverse
        class_match = lines.first.to_s.match(/\Averified class (Stack|LinkedStack)\[([A-Z][A-Za-z0-9_]*)\]\z/)
        if !class_match && lines.first.to_s.match?(/\Averified class (?:Stack|LinkedStack)\[/)
          return failure('STACK_GENERIC_CONSTRAINT_UNVERIFIED', 'only one unconstrained type parameter is supported; service constraints need their full contract evidence')
        end
        klass, type_variable = class_match&.captures
        return failure('STACK_MODEL_CLASS', 'expected one complete verified Stack[T] or LinkedStack[T]') unless klass && lines.last == 'end'
        return failure('STACK_GENERIC_PARAMETER_RESERVED', 'generic parameter cannot shadow a built-in return type') if %w[Unit Integer Bool String].include?(type_variable)
        return failure('STACK_SOURCE_STRUCTURE', 'the supported source contains one class, two methods, and three matching end lines') unless
          lines.count(lines.first) == 1 &&
          lines.count { |line| line.match?(/\Averified class\b/) } == 1 &&
          lines.count { |line| line.match?(/\Averified def\b/) } == 2 && lines.count('end') == 3
        linked = klass == 'LinkedStack'
        model_line = linked ? "model items -> Seq[#{type_variable}] = reverse(traverse(@head))" : "model items -> Seq[#{type_variable}] = snapshot(@items)"
        field_line = linked ? "@head: Node[#{type_variable}]?" : "@items: Array[#{type_variable}]"
        model_declarations = lines.select { |line| line.match?(/\Amodel\b/) }
        return failure('STACK_MODEL_DECLARATION', "expected only #{model_line}") unless model_declarations == [model_line]
        representation_fields = lines.select { |line| line.match?(/\A@[a-z_]\w*\s*:/) }
        return failure('STACK_MODEL_REPRESENTATION', "expected only representation field #{field_line}") unless
          representation_fields == [field_line]
        return failure('STACK_MODEL_ASSUMPTION', 'unverified generic laws or assumptions are not accepted') if lines.any? { |line| line.match?(/\A(?:assume|axiom|law|constraint)\b/) }

        methods, parse_error = parse_methods(lines)
        return parse_error if parse_error
        return failure('STACK_METHOD_COVERAGE', 'exactly one push and one pop operation are required') unless methods.keys.sort == %w[pop push]
        push_error = validate_push(methods.fetch('push'), linked, type_variable)
        return push_error if push_error.is_a?(Hash)
        pop_error = validate_pop(methods.fetch('pop'), linked, type_variable)
        return pop_error if pop_error.is_a?(Hash)

        lean_source = proof_source(linked)
        lean = Lean.new.check(lean_source)
        return unknown('STACK_LEAN_REPLAY_FAILED', lean[:output], lean_source, linked: linked) unless lean[:valid]
        method_scope = linked ? 'LinkedStack' : 'Stack'
        obligations = %w[push pop].map do |name|
          theorem = name == 'push' ? 'rubyvow_push_model' : 'rubyvow_pop_model'
          { id: "#{method_scope}.#{name}:model_correspondence", claim: name == 'push' ? 'model.items after push is old(model.items).append(value)' : 'pop returns the last model item and removes exactly that item',
            status: 'CONDITIONAL', scope: 'Seq abstract model', backend: 'lean', assurance: 'kernel_checked_abstract_model',
            basis: 'conditional', axioms: lean[:used_axioms] || [], assumptions: [
              linked ? 'the external Node primitive stores value and next exactly as the checked constructor and field accesses specify' :
                'the checked Array field uses Ruby Array push/pop semantics and snapshot copies the sequence contents',
              "#{type_variable} values remain stable while stored; mutation through aliases is outside this model",
              "Ruby Seq equality for a concrete #{type_variable} instantiation agrees with Lean equality and has no unmodeled effects"
            ],
            trusted_components: ['Prism', "RubyVow Stack[#{type_variable}] source grammar",
              linked ? 'Node primitive semantics' : 'Ruby Array semantics and RubyVow snapshot primitive', 'Lean kernel'], dependency_ids: [],
            evidence: { theorem: theorem, lean_source: lean_source, lean_output: lean[:output], lean_valid: true,
                        used_axioms: lean[:used_axioms] || [], approved_axiom_types: lean[:approved_axiom_types] || [] },
            counterexample: nil, reason_codes: ['STACK_SOURCE_TRANSLATION_TCB'] }
        end
        source_digest = Digest::SHA256.hexdigest(source.to_s.b)
        instance_rows = generic_instantiation_obligations(method_scope, type_variable, instantiations, source_digest, methods)
        return failure('STACK_INSTANTIATIONS', 'instantiations must be an array of concrete type names') unless instance_rows
        if instance_rows.map { |item| item[:instantiation] }.compact.uniq.length != instance_rows.map { |item| item[:instantiation] }.compact.length
          return failure('STACK_INSTANTIATION_DUPLICATE', 'each concrete generic instantiation must be unique')
        end
        obligations.concat(instance_rows)
        status = obligations.any? { |item| item[:status] == 'UNKNOWN' } ? 'UNKNOWN' : 'CONDITIONAL'
        { schema: 3, target: ["#{method_scope}.push", "#{method_scope}.pop"], status: status, obligations: obligations, errors: [],
          complete: false, independent_checker: false,
          generic_parameter: { name: type_variable, laws_used: ['Seq equality uses element equality'],
            operations_on_parameter: ['equality through Seq#=='], generic_methods: %w[push pop],
            method_templates: methods.to_h do |name, method|
              [name, { type_parameters: [type_variable], parameters: method[:params], return_type: method[:return_type],
                requires: method[:lines].grep(/\Arequires /), ensures: method[:lines].grep(/\Aensures /),
                effects: method[:lines].grep(/\A(?:modifies|reads|writes|calls|effects) /) }]
            end,
            instantiations: instance_rows.map { |item| item[:instantiation] }.compact } }
      rescue StandardError => error
        unknown('STACK_MODEL_UNSUPPORTED', "#{error.class}: #{error.message}")
      end

      private

      def parse_methods(lines)
        methods = {}
        index = 0
        while index < lines.length
          line = lines[index]
          if (match = line.match(/\Averified def (push|pop)\((.*?)\) -> (Unit|[A-Z][A-Za-z0-9_]*)\z/))
            name = match[1]
            return [nil, failure('STACK_DUPLICATE_METHOD', "duplicate Stack.#{name}")] if methods.key?(name)
            finish = (index + 1...lines.length).find { |candidate| lines[candidate] == 'end' }
            return [nil, failure('STACK_METHOD_UNCLOSED', "Stack.#{name} is missing end")] unless finish
            methods[name] = { header: match[0], params: match[2], return_type: match[3], lines: lines[(index + 1)...finish] }
            index = finish
          elsif line.empty? || line.match?(/\Amodel items -> Seq\[[A-Z][A-Za-z0-9_]*\] = (?:snapshot\(@items\)|reverse\(traverse\(@head\)\))\z/) ||
              line.match?(/\A@items: Array\[[A-Z][A-Za-z0-9_]*\]\z/) || line.match?(/\A@head: Node\[[A-Z][A-Za-z0-9_]*\]\?\z/) ||
              line.match?(/\Averified class (?:Stack|LinkedStack)\[[A-Z][A-Za-z0-9_]*\]\z/) || line == 'end'
            # Expected class-level declarations and method terminators.
          else
            return [nil, failure('STACK_UNMODELED_CLASS_CONTENT', "unmodeled class declaration or statement: #{line}")]
          end
          index += 1
        end
        [methods, nil]
      end

      def validate_push(method, linked, type_variable)
        return failure('STACK_PUSH_TYPE', "push must have one #{type_variable} argument and return Unit") unless method[:params] == "value: #{type_variable}" && method[:return_type] == 'Unit'
        field = linked ? '@head' : '@items'
        return failure('STACK_EFFECT_INCREASE', "push may modify only #{field}") unless method[:lines].count("modifies #{field}") == 1 && method[:lines].none? { |line| line.match?(/\A(?:reads|writes|calls|effects)\b/) }
        return failure('STACK_PUSH_CONTRACT', 'push postcondition must append at the sequence tail') unless method[:lines].count(PUSH_POST) == 1
        clauses = method[:lines].grep(/\A(?:requires|ensures|modifies|reads|writes|calls|effects|fails|no_raise|pure|decreases|assume|axiom|law|constraint)\b/)
        return failure('STACK_PUSH_CONTRACT_COVERAGE', 'push contains an unmodeled precondition, postcondition, effect, or proof clause') unless
          clauses.sort == ["modifies #{field}", PUSH_POST].sort
        body = method[:lines].reject { |line| line == "modifies #{field}" || line.start_with?('ensures ') }
        expected = linked ? ['@head = Node.new(value, @head)', 'nil'] : ['@items.push(value)', 'nil']
        return failure(linked ? 'STACK_REPRESENTATION_MISMATCH' : 'STACK_ARRAY_LEAK', 'push implementation does not establish the sequence append model') unless body == expected
        parse_ruby_body(body)
      end

      def validate_pop(method, linked, type_variable)
        return failure('STACK_POP_TYPE', "pop must have no arguments and return #{type_variable}") unless method[:params].empty? && method[:return_type] == type_variable
        field = linked ? '@head' : '@items'
        return failure('STACK_EFFECT_INCREASE', "pop may modify only #{field}") unless method[:lines].count("modifies #{field}") == 1 && method[:lines].none? { |line| line.match?(/\A(?:reads|writes|calls|effects)\b/) }
        return failure('STACK_POP_PRECONDITION', 'pop must require a nonempty model sequence') unless method[:lines].count('requires model.items.size > 0') == 1
        return failure('STACK_POP_CONTRACT', 'pop must return the last item and remove exactly that item') unless method[:lines].count(POP_RESULT) == 1 && method[:lines].count(POP_MODEL) == 1
        clauses = method[:lines].grep(/\A(?:requires|ensures|modifies|reads|writes|calls|effects|fails|no_raise|pure|decreases|assume|axiom|law|constraint)\b/)
        return failure('STACK_POP_CONTRACT_COVERAGE', 'pop contains an unmodeled precondition, postcondition, effect, or proof clause') unless
          clauses.sort == ['requires model.items.size > 0', "modifies #{field}", POP_RESULT, POP_MODEL].sort
        body = method[:lines].reject { |line| line == "modifies #{field}" || line.start_with?('requires ', 'ensures ') }
        expected = linked ? ['value = @head.value', '@head = @head.next', 'value'] : ['@items.pop']
        return failure('STACK_REPRESENTATION_MISMATCH', 'pop implementation does not remove and return the sequence tail') unless body == expected
        parse_ruby_body(body)
      end

      def parse_ruby_body(lines)
        parsed = Prism.parse(lines.join("\n"))
        return failure('STACK_RUBY_SYNTAX', parsed.errors.first.message) unless parsed.success?
        true
      end

      # Genericity alone does not make Ruby's Seq equality lawful. Check the
      # universal algebraic laws in Lean for built-in concrete types, then
      # preserve the Ruby-to-Lean equality correspondence as an explicit TCB
      # dependency. User-defined types remain UNKNOWN until their service
      # contract and concrete implementation evidence are supplied.
      def generic_instantiation_obligations(scope, type_variable, instantiations, source_digest, methods)
        return nil unless instantiations.is_a?(Array)
        instantiations.map do |raw|
          type_name = raw.is_a?(Hash) ? (raw[:type] || raw['type']) : raw
          type_name = type_name.to_s
          lean_type = { 'Integer' => 'Int', 'Bool' => 'Bool', 'String' => 'String' }[type_name]
          unless lean_type
            next({ id: "#{scope}[#{type_name}]:generic_instantiation", instantiation: type_name,
              claim: "#{type_variable}=#{type_name} satisfies the generic Seq equality requirements", status: 'UNKNOWN',
              scope: 'generic type instantiation', backend: 'none', assurance: 'unknown', basis: nil,
              axioms: [], assumptions: [], trusted_components: [], dependency_ids: [], source_digest: source_digest, evidence: nil,
              counterexample: nil, reason_codes: ['GENERIC_INSTANTIATION_UNPROVEN'] })
          end
          safe_name = type_name.gsub(/[^A-Za-z0-9_]/, '_')
          source = <<~LEAN
            import Std
            set_option autoImplicit false
            theorem rubyvow_eq_refl_#{safe_name} (x : #{lean_type}) : x = x := by rfl
            theorem rubyvow_eq_symm_#{safe_name} {x y : #{lean_type}} (h : x = y) : y = x := by exact Eq.symm h
            theorem rubyvow_eq_trans_#{safe_name} {x y z : #{lean_type}} (hxy : x = y) (hyz : y = z) : x = z := by exact Eq.trans hxy hyz
          LEAN
          checked = Lean.new.check(source)
          instantiated_methods = methods.to_h do |name, method|
            [name, { parameters: method[:params].gsub(/\b#{Regexp.escape(type_variable)}\b/, type_name),
              return_type: method[:return_type].gsub(/\b#{Regexp.escape(type_variable)}\b/, type_name),
              preconditions: method[:lines].grep(/\Arequires /),
              guarantees: method[:lines].grep(/\Aensures /),
              effects: method[:lines].grep(/\A(?:modifies|reads|writes|calls|effects) /) }]
          end
          { id: "#{scope}[#{type_name}]:generic_instantiation", instantiation: type_name,
            claim: "#{type_variable}=#{type_name} satisfies the generic Seq equality requirements",
            status: checked[:valid] ? 'CONDITIONAL' : 'UNKNOWN', scope: 'generic type instantiation',
            backend: 'lean', assurance: checked[:valid] ? 'kernel_checked_type_laws' : 'unknown', basis: checked[:valid] ? 'conditional' : nil,
            axioms: checked[:used_axioms] || [], assumptions: checked[:valid] ?
              ["Ruby Array#== and Seq snapshots for #{type_name} correspond to checked Lean equality"] : [],
            trusted_components: ['RubyVow type-instantiation grammar', 'Ruby Array equality', 'Lean kernel'],
            dependency_ids: [], source_digest: source_digest, artifact_digest: Digest::SHA256.hexdigest(source.b),
            evidence: { lean_source: source, lean_output: checked[:output],
              lean_valid: checked[:valid], used_axioms: checked[:used_axioms] || [],
              approved_axiom_types: Lean::APPROVED_AXIOM_TYPES,
              obligation_classes: %w[preconditions guarantees effects termination equality_laws],
              instantiated_methods: instantiated_methods,
              preconditions: instantiated_methods.values.flat_map { |method| method.fetch(:preconditions) },
              guarantees: instantiated_methods.values.flat_map { |method| method.fetch(:guarantees) },
              effects: instantiated_methods.values.flat_map { |method| method.fetch(:effects) },
              termination: { status: 'CONDITIONAL', basis: 'Array/Node primitive operations terminate under their declared runtime semantics' },
              equality_laws: %w[reflexivity symmetry transitivity] },
            counterexample: nil, reason_codes: checked[:valid] ? ['GENERIC_INSTANCE_REQUIRES_RUBY_MAPPING'] : ['GENERIC_INSTANCE_LEAN_REPLAY_FAILED'] }
        end
      end

      def proof_source(linked)
        if linked
          <<~LEAN
            import Std
            set_option autoImplicit false
            def rubyvow_linkedModel {α : Type} (headToTail : List α) : List α := headToTail.reverse
            def rubyvow_popLast {α : Type} : List α → Option (List α × α)
              | items => match items.reverse with
                | [] => none
                | value :: reversedPrefix => some (reversedPrefix.reverse, value)
            theorem rubyvow_push_model {α : Type} (head : List α) (value : α) : rubyvow_linkedModel (value :: head) = rubyvow_linkedModel head ++ [value] := by
              simp [rubyvow_linkedModel]
            theorem rubyvow_pop_model {α : Type} (head : List α) (value : α) : rubyvow_popLast (rubyvow_linkedModel (value :: head)) = some (rubyvow_linkedModel head, value) := by
              simp [rubyvow_popLast, rubyvow_linkedModel]
          LEAN
        else
          <<~LEAN
          import Std
          set_option autoImplicit false
          def rubyvow_pushModel {α : Type} (items : List α) (value : α) : List α := items ++ [value]
          def rubyvow_popLast {α : Type} : List α → Option (List α × α)
            | items => match items.reverse with
              | [] => none
              | value :: reversedPrefix => some (reversedPrefix.reverse, value)
          theorem rubyvow_push_model {α : Type} (items : List α) (value : α) : rubyvow_pushModel items value = items ++ [value] := by rfl
          theorem rubyvow_pop_model {α : Type} (items : List α) (value : α) : rubyvow_popLast (items ++ [value]) = some (items, value) := by
            simp [rubyvow_popLast, List.reverse_append]
          LEAN
        end
      end

      def failure(code, message)
        { schema: 3, target: ['Stack'], status: 'ERROR', obligations: [], errors: [{ code: code, message: message }] }
      end

      def unknown(code, message, lean_source = nil, linked: false)
        scope = linked ? 'LinkedStack' : 'Stack'
        representation = linked ? 'linked-node representation' : 'generic Array representation'
        { schema: 3, target: [scope], status: 'UNKNOWN',
          obligations: [{ id: "#{scope}:model_correspondence", claim: "#{representation} preserves the Seq model", status: 'UNKNOWN',
                         scope: 'Seq abstract model', backend: 'lean', assurance: 'unknown', assumptions: [],
                         evidence: lean_source && { lean_source: lean_source }, counterexample: nil, reason_codes: [code] }],
          errors: [{ code: code, message: message }] }
      end
    end
  end
end
