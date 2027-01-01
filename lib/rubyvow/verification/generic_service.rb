# frozen_string_literal: true

require 'digest'
require 'prism'

module RubyVow
  module Verification
    # Checks explicit service evidence for one generic method instantiation.
    # This adapter never derives laws or effects from RBS or Ruby method names.
    class GenericService
      REQUIRED_CLASSES = %w[preconditions guarantees effects termination laws].freeze

      def check(method:, instantiation:, service:, source_binding:)
        return failure('GENERIC_METHOD_METADATA_MISSING', 'method must include explicit type_parameters and clauses') unless
          method.is_a?(Hash) && method[:type_parameters].is_a?(Array) && method[:clauses].is_a?(Array)
        parameter = method[:type_parameters].find { |item| item[:constraint].to_s == service_name(service) }
        return unknown('GENERIC_SERVICE_NOT_BOUND', 'no method type variable names this service constraint') unless parameter
        return failure('GENERIC_INSTANTIATION_TYPE_MISMATCH', 'service instantiation type must be a nonempty concrete name') unless
          instantiation.is_a?(Hash) && instantiation[:type].is_a?(String) && instantiation[:type].match?(/\A[A-Z][A-Za-z0-9_:]*\z/)
        return unknown('GENERIC_SERVICE_EVIDENCE_MISSING', 'service must explicitly provide operations, effects, termination, and law evidence') unless service.is_a?(Hash)

        operation_name = service[:operation].to_s
        implementation_types = service[:implementations] || {}
        concrete_implementation = implementation_types[instantiation[:type]] || implementation_types[instantiation[:type].to_sym]
        operation = if concrete_implementation.is_a?(Hash)
                      concrete_implementation[operation_name] || concrete_implementation[operation_name.to_sym]
                    end
        return unknown('GENERIC_SERVICE_OPERATION_MISSING', "#{instantiation[:type]} has no explicit #{operation_name} implementation evidence") unless operation.is_a?(Hash)
        contracts = service[:operations] || {}
        contract = contracts[operation_name] || contracts[operation_name.to_sym]
        return unknown('GENERIC_SERVICE_CONTRACT_MISSING', "#{service_name(service)} has no explicit #{operation_name} contract") unless contract.is_a?(Hash)
        return failure('GENERIC_SERVICE_OPERATION_MALFORMED', 'service contract and implementation must provide complete typed operation fields') unless
          valid_operation_shape?(contract) && valid_operation_shape?(operation)

        # Compare the entire externally stated operation contract after T substitution.
        expected = substitute(contract, parameter[:name], instantiation[:type])
        mismatches = []
        %i[parameters return_type requires ensures].each do |field|
          mismatches << field.to_s unless canonical(operation[field]) == canonical(expected[field])
        end
        return failure('GENERIC_SERVICE_CONTRACT_MISMATCH', "instantiated operation differs in #{mismatches.join(', ')}") unless mismatches.empty?

        declared_effects = normalize_effects(expected[:effects])
        actual_effects = normalize_effects(operation[:effects])
        return failure('GENERIC_SERVICE_EFFECT_MISMATCH', 'implementation effects exceed or differ from the service contract') unless actual_effects == declared_effects
        unless source_binding.is_a?(Hash) && operation[:source_binding].is_a?(Hash) &&
               canonical(operation[:source_binding]) == canonical(source_binding)
          return failure('GENERIC_SERVICE_IMPLEMENTATION_BINDING_MISMATCH', 'service evidence is not bound to the parsed concrete implementation')
        end
        return unknown('GENERIC_SERVICE_TERMINATION_MISSING', 'total generic operations need explicit termination evidence') unless operation[:termination] == 'checked'
        law_evidence = operation[:law_evidence]
        return unknown('GENERIC_SERVICE_LAWS_MISSING', 'used equality or ordering laws require explicit replayable Lean evidence') unless
          law_evidence.is_a?(Hash) && law_evidence[:lean_source].is_a?(String) && !law_evidence[:laws].to_a.empty?
        exact_source, exact_error = exact_law_source(law_evidence, operation_name, instantiation[:type], source_binding)
        return unknown('GENERIC_SERVICE_LAWS_UNSUPPORTED', exact_error) unless exact_source

        replay = Lean.new.check(exact_source)
        return unknown('GENERIC_SERVICE_LAW_REPLAY_FAILED', replay[:output].to_s) unless replay[:valid]
        obligations = REQUIRED_CLASSES.map do |kind|
          { id: "#{instantiation[:type]}.#{operation_name}:#{kind}", class: kind,
            status: 'CONDITIONAL', basis: 'conditional', reason_codes: ['GENERIC_SERVICE_EXPLICIT_EVIDENCE_TCB'] }
        end
        { schema: 3, target: ["#{instantiation[:type]}.#{operation_name}"], status: 'CONDITIONAL',
          complete: false, independent_checker: false, obligations: obligations, errors: [],
          evidence: { service: service_name(service), operation: operation_name, type: instantiation[:type],
            instantiated_contract: expected, effects: actual_effects, termination: operation[:termination],
            laws: law_evidence[:laws], lean_source: exact_source, lean_valid: true,
            used_axioms: replay[:used_axioms] || [], approved_axiom_types: replay[:approved_axiom_types] || {},
            obligation_classes: REQUIRED_CLASSES,
            artifact_digest: Digest::SHA256.hexdigest(exact_source.b), source_binding: source_binding },
          assumptions: ['service implementation and its precondition/guarantee evidence are bound to the supplied implementation manifest',
            'the explicit Lean law proof applies to this concrete type and its equality or ordering operation'] }
      end

      private

      def service_name(service)
        service.is_a?(Hash) ? service[:name].to_s : ''
      end

      def substitute(value, variable, concrete)
        case value
        when String then value.gsub(/\b#{Regexp.escape(variable)}\b/, concrete)
        when Array then value.map { |item| substitute(item, variable, concrete) }
        when Hash then value.to_h { |key, item| [key, substitute(item, variable, concrete)] }
        else value
        end
      end

      def exact_law_source(evidence, operation_name, concrete_type, source_binding)
        lean_type = { 'Integer' => 'Int' }[concrete_type]
        return [nil, "no exact Lean service type mapping for #{concrete_type}"] unless lean_type
        return [nil, 'only the compare service with reflexivity and transitivity laws is currently supported'] unless
          operation_name == 'compare' && evidence[:laws].sort == %w[reflexivity transitivity]
        function = evidence[:lean_function].to_s
        return [nil, 'Lean comparison function name is malformed'] unless function.match?(/\Arubyvow_compare_[A-Z][A-Za-z0-9_]*\z/)
        source_expression = source_to_lean(source_binding[:source_body].to_s, source_binding[:parameter_names])
        return [nil, 'the concrete operation body is outside the supported pure two-integer AST subset'] unless source_expression
        source = evidence[:lean_source]
        required = <<~LEAN
          theorem rubyvow_required_source_model (x y : #{lean_type}) : #{function} x y = (#{source_expression}) := by
            unfold #{function}
            omega
          theorem rubyvow_required_reflexivity (x : #{lean_type}) : #{function} x x = 0 := by
            exact rubyvow_law_reflexivity x
          theorem rubyvow_required_transitivity (x y z : #{lean_type})
              (hxy : #{function} x y ≤ 0) (hyz : #{function} y z ≤ 0) : #{function} x z ≤ 0 := by
            exact rubyvow_law_transitivity x y z hxy hyz
        LEAN
        ["#{source}\n#{required}", nil]
      end

      def valid_operation_shape?(operation)
        return false unless operation.is_a?(Hash)
        return false unless %i[parameters return_type requires ensures effects].all? { |field| operation.key?(field) }
        parameters = operation[:parameters]
        return false unless parameters.is_a?(Array) && parameters.all? do |parameter|
          parameter.is_a?(Hash) && parameter[:name].is_a?(String) && parameter[:type].is_a?(String)
        end
        return false unless operation[:return_type].is_a?(String)
        return false unless %i[requires ensures].all? do |field|
          operation[field].is_a?(Array) && operation[field].all? { |item| item.is_a?(String) }
        end
        operation[:effects].is_a?(Hash) && operation[:effects].values.all? do |items|
          items.is_a?(Array) && items.all? { |item| item.is_a?(String) }
        end
      end

      def source_to_lean(source, parameter_names)
        return nil unless parameter_names.is_a?(Array) && parameter_names.length == 2 &&
                          parameter_names.uniq.length == 2 && parameter_names.all? { |name| name.to_s.match?(/\A[a-z_]\w*\z/) }
        left_name, right_name = parameter_names
        parsed = Prism.parse(source)
        return nil unless parsed.success? && parsed.value.statements.body.length == 1
        expression = parsed.value.statements.body.first
        translate = lambda do |node|
          if node.is_a?(Prism::ParenthesesNode)
            inner = node.body
            node = inner.is_a?(Prism::StatementsNode) ? inner.body.first : inner
          end
          if node.is_a?(Prism::CallNode) && node.receiver.nil? && node.arguments.nil?
            { left_name => 'x', right_name => 'y', 'x' => 'x', 'y' => 'y' }[node.name.to_s]
          elsif node.is_a?(Prism::CallNode) && node.name == :-@ && node.receiver
            inner = translate.call(node.receiver)
            inner && "(-#{inner})"
          elsif node.is_a?(Prism::CallNode) && node.receiver && node.arguments&.arguments&.length == 1
            operator = node.name.to_s
            left = translate.call(node.receiver)
            right_node = node.arguments.arguments.first
            right = translate.call(right_node)
            if operator == '-@' && node.receiver.nil?
              inner = translate.call(node.arguments.arguments.first)
              inner && "(-#{inner})"
            elsif %w[+ -].include?(operator) && left && right
              "(#{left} #{operator} #{right})"
            elsif operator == '+' && left && right_node.is_a?(Prism::ParenthesesNode) && right_node.body.is_a?(Prism::CallNode) && right_node.body.name == :-@ && right_node.body.receiver.nil?
              inner = translate.call(right_node.body.arguments.arguments.first)
              inner && "(#{left} + (-#{inner}))"
            else
              nil
            end
          elsif node.is_a?(Prism::CallNode) && node.name == :-@ && node.receiver.nil? && node.arguments&.arguments&.length == 1
            inner = translate.call(node.arguments.arguments.first)
            inner && "(-#{inner})"
          else
            nil
          end
        end
        translate.call(expression)
      rescue StandardError
        nil
      end

      def normalize_effects(value)
        return nil unless value.is_a?(Hash)
        value.to_h { |key, entries| [key.to_s, Array(entries).map(&:to_s).sort] }.sort.to_h
      end

      def canonical(value)
        case value
        when Hash then value.to_h { |key, item| [key.to_s, canonical(item)] }.sort.to_h
        when Array then value.map { |item| canonical(item) }
        else value
        end
      end

      def failure(code, message)
        { schema: 3, status: 'ERROR', complete: false, obligations: [], errors: [{ code: code, message: message }] }
      end

      def unknown(code, message)
        { schema: 3, status: 'UNKNOWN', complete: false,
          obligations: [{ id: 'generic_service:instantiation', status: 'UNKNOWN', reason_codes: [code] }],
          errors: [{ code: code, message: message }] }
      end
    end
  end
end
