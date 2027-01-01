# frozen_string_literal: true

require 'digest'
require 'json'
require 'prism'
require_relative '../frontend/source'
require_relative '../build'
require_relative 'checker'
require_relative 'lean'

module RubyVow
  module Verification
    # Independent validation for the currently supported generic service slice.
    # It starts from the actual RubyVow source and sibling manifest, then checks
    # every service obligation and every specialized method obligation emitted
    # for those instantiations. It never promotes conditional evidence.
    module GenericServiceReplay
      SERVICE_SCOPE = 'generic service instantiation'
      SERVICE_CLASSES = %w[preconditions guarantees effects termination laws].freeze
      module_function

      def verify(path:, report:)
        report = stringify(report)
        source_path = File.expand_path(path)
        source = File.binread(source_path).force_encoding(Encoding::UTF_8)
        return reject('GENERIC_SOURCE_ENCODING') unless source.valid_encoding?
        frontend = Frontend::Source.new(source_path, source).parse
        return reject('GENERIC_SOURCE_PARSE_FAILED') unless frontend.errors.empty?
        methods = frontend.methods
        generic_methods = methods.select { |method| Array(method[:type_parameters]).any? }
        return unknown('GENERIC_NO_METHODS') if generic_methods.empty?
        manifest_path = source_path.sub(/\.(?:rbv|rbvs)\z/, '.services.json')
        unless File.file?(manifest_path)
          source_digest = Digest::SHA256.hexdigest(source.b)
          expected = generic_methods.map { |method| missing_manifest_row(method, source_digest) }
          return validate_unknown_report(report, source_path, [[source_path, source_digest]], expected,
            'GENERIC_SERVICE_MANIFEST_MISSING')
        end
        manifest_source = File.binread(manifest_path).force_encoding(Encoding::UTF_8)
        parsed_manifest = JSON.parse(manifest_source, allow_duplicate_key: false)
        return reject('GENERIC_SERVICE_MANIFEST_INVALID') unless parsed_manifest.is_a?(Hash) && parsed_manifest['schema'] == 1 && parsed_manifest['bindings'].is_a?(Array)

        input_rows = [[source_path, Digest::SHA256.hexdigest(source.b)], [manifest_path, Digest::SHA256.hexdigest(manifest_source.b)]]
        input_rows.sort_by!(&:first)
        expected_policy_digest = Digest::SHA256.hexdigest(input_rows.map { |input_path, sha| "#{input_path}\0#{sha}" }.join("\n"))
        return reject('GENERIC_INPUT_MANIFEST_MISMATCH') unless report['policy_digest'] == expected_policy_digest
        return reject('GENERIC_INPUT_MANIFEST_MISMATCH') unless manifest_matches?(report['input_manifest'], input_rows)

        rows = parsed_manifest['bindings']
        return reject('GENERIC_BINDINGS_INVALID') unless rows.all? { |row| row.is_a?(Hash) }
        binding_keys = rows.map { |row| [row['method_target'], row['type_parameter'], row['type']] }
        return reject('GENERIC_BINDING_DUPLICATE') unless binding_keys.uniq.length == binding_keys.length
        required_binding_pairs = generic_methods.flat_map do |method|
          Array(method[:type_parameters]).filter_map do |parameter|
            [method[:target], parameter[:name]] if parameter[:constraint]
          end
        end
        all_parameter_pairs = generic_methods.flat_map do |method|
          Array(method[:type_parameters]).map { |parameter| [method[:target], parameter[:name]] }
        end
        actual_binding_keys = binding_keys.map { |method_target, type_variable, type_name| [method_target, type_variable, type_name] }
        actual_binding_pairs = actual_binding_keys.map { |method_target, type_variable, _type_name| [method_target, type_variable] }.uniq

        expected_service = []
        expected_method = []
        rows.each do |binding|
          method = generic_methods.find { |candidate| candidate[:target] == binding['method_target'] }
          parameter = method && Array(method[:type_parameters]).find { |item| item[:name] == binding['type_parameter'] }
          type_name = binding['type']
          service = binding['service']
          return reject('GENERIC_BINDING_MISMATCH') unless method && parameter && parameter[:constraint].to_s == service&.dig('name').to_s
          return reject('GENERIC_BINDING_MISMATCH') unless type_name.is_a?(String) && type_name.match?(/\A[A-Z][A-Za-z0-9_:]*\z/)
          concrete_method, operation, contract = bound_service_operation(service, type_name, methods)
          return reject('GENERIC_IMPLEMENTATION_MISSING') unless concrete_method
          source_digest = Digest::SHA256.hexdigest(source.b)
          binding_evidence = stringify(source_binding(concrete_method, source_digest))
          if operation['source_binding'].is_a?(Hash) && operation.dig('source_binding', 'source_digest') != source_digest
            expected_service << stale_binding_row(method, type_name, expected_policy_digest)
            next
          end
          return reject('GENERIC_IMPLEMENTATION_BINDING_MISMATCH') unless canonical(operation['source_binding']) == canonical(binding_evidence)
          return reject('GENERIC_OPERATION_CONTRACT_MISMATCH') unless source_contract_matches?(operation, concrete_method, parameter[:name], type_name)
          expected_contract = substitute(contract, parameter[:name], type_name)
          return reject('GENERIC_SERVICE_CONTRACT_MISMATCH') unless operation_contract_matches?(operation, contract, parameter[:name], type_name)

          law_source = exact_law_source(operation.dig('law_evidence'), service['operation'], type_name, binding_evidence)
          unless law_source
            expected_service << unknown_service_row(method, parameter[:name], type_name, service['name'],
              'GENERIC_SERVICE_LAWS_UNSUPPORTED', expected_policy_digest)
            next
          end
          lean = Lean.new.check(law_source)
          unless lean[:valid]
            expected_service << unknown_service_row(method, parameter[:name], type_name, service['name'],
              'GENERIC_SERVICE_LAW_REPLAY_FAILED', expected_policy_digest)
            next
          end
          expected_service.concat(service_obligation_rows(method, parameter[:name], type_name, service, expected_contract,
            operation, binding_evidence, law_source, lean, expected_policy_digest))
          expected_method.concat(specialized_method_rows(method, parameter[:name], type_name, source_path,
            expected_policy_digest, source, backend: report['verification_backend']))
        end
        (all_parameter_pairs - actual_binding_pairs).each do |method_target, variable|
          method = generic_methods.find { |candidate| candidate[:target] == method_target }
          expected_service << missing_instantiation_row(method, variable, expected_policy_digest)
        end
        actual_service = Array(report['obligations']).select { |item| item.is_a?(Hash) && item['scope'] == SERVICE_SCOPE }
        actual_specialized = Array(report['obligations']).select { |item| item.is_a?(Hash) && item['id'].to_s.include?('[generic:') }
        expected_service_ids = expected_service.map { |item| item['id'] }.sort
        expected_method_ids = expected_method.map { |item| item['id'] }.sort
        return reject('GENERIC_SERVICE_OBLIGATION_COVERAGE') unless actual_service.map { |item| item['id'] }.sort == expected_service_ids
        return reject('GENERIC_METHOD_OBLIGATION_COVERAGE') unless actual_specialized.map { |item| item['id'] }.sort == expected_method_ids

        expected_service_by_id = expected_service.to_h { |item| [item['id'], item] }
        expected_service.each do |expected|
          actual = actual_service.find { |item| item['id'] == expected['id'] }
          field_mismatch = claim_field_mismatch(actual, expected)
          return reject("GENERIC_SERVICE_CLAIM_MISMATCH:#{expected['id']}:#{field_mismatch}") if field_mismatch
          evidence_mismatch = hash_field_mismatch(actual['evidence'], expected['evidence'])
          return reject("GENERIC_SERVICE_EVIDENCE_MISMATCH:#{expected['id']}:#{evidence_mismatch}") if evidence_mismatch
          if expected['evidence'].is_a?(Hash)
            return reject("GENERIC_SERVICE_AXIOM_TYPES_MISMATCH:#{expected['id']}") unless
              canonical(actual.dig('evidence', 'approved_axiom_types')) == canonical(Lean::APPROVED_AXIOM_TYPES)
          end
          return reject("GENERIC_SERVICE_STATUS_INVALID:#{expected['id']}") unless
            actual['status'] == expected['status'] && actual['basis'] == expected['basis']
          return reject("GENERIC_SERVICE_REFERENCE_MISMATCH:#{expected['id']}") unless proof_reference_matches?(report, actual, expected_policy_digest)
        end
        expected_method.each do |expected|
          actual = actual_specialized.find { |item| item['id'] == expected['id'] }
          return reject("GENERIC_METHOD_CLAIM_MISMATCH:#{expected['id']}") unless
            actual && %w[claim scope requested_scope backend assurance basis axioms dependency_ids reason_codes].all? do |field|
              canonical(actual[field]) == canonical(expected[field])
            end && actual['source_digest'] == expected_policy_digest
          return reject("GENERIC_METHOD_STATUS_MISMATCH:#{expected['id']}") unless actual['status'] == expected['status']
          return reject("GENERIC_METHOD_ARTIFACT_MISMATCH:#{expected['id']}") unless actual['artifact_digest'] == expected['artifact_digest']
          return reject("GENERIC_METHOD_REFERENCE_MISMATCH:#{expected['id']}") unless proof_reference_matches?(report, actual, expected_policy_digest)
          if %w[PROVED SMT_VALID].include?(actual['status'])
            evidence = actual['evidence']
            expected_source = expected.dig('evidence', 'lean_source')
            return reject("GENERIC_METHOD_PROOF_MISMATCH:#{expected['id']}") unless
              evidence.is_a?(Hash) && evidence['lean_source'] == expected_source &&
              actual['artifact_digest'] == Digest::SHA256.hexdigest(expected_source.to_s.b)
            replay = Lean.new.check(expected_source)
            return reject("GENERIC_METHOD_PROOF_REPLAY_FAILED:#{expected['id']}") unless replay[:valid]
            return reject("GENERIC_METHOD_AXIOMS_MISMATCH:#{expected['id']}") unless actual['axioms'] == replay[:used_axioms]
            %w[z3 lean_valid used_axioms approved_axiom_types witness].each do |field|
              return reject("GENERIC_METHOD_EVIDENCE_MISMATCH:#{expected['id']}") unless
                canonical(evidence[field]) == canonical(expected.dig('evidence', field))
            end
          end
        end
        expected_generic_ids = expected_service_ids + expected_method_ids
        return reject('GENERIC_REPORT_EXPECTED_KEYS_MISMATCH') unless
          (Array(report['expected_keys']) & expected_generic_ids).sort == expected_generic_ids.sort
        expected_checked = (expected_service + expected_method).select { |item| item['status'] != 'UNKNOWN' }.map { |item| item['id'] }.sort
        return reject('GENERIC_REPORT_CHECKED_KEYS_MISMATCH') unless
          (Array(report['checked_keys']) & expected_generic_ids).sort == expected_checked
        return reject('GENERIC_REPORT_PROMOTION') if report['status'] == 'PROVED' && expected_service.any?
        { valid: true, decision: 'UNKNOWN', errors: [], expected_obligations: expected_service + expected_method,
          checked_keys: (expected_service + expected_method).select { |item| item['status'] != 'UNKNOWN' }.map { |item| item['id'] }.sort }
      rescue JSON::ParserError, KeyError, TypeError, ArgumentError => error
        reject("GENERIC_REPLAY_INPUT_INVALID:#{error.class}")
      rescue StandardError => error
        reject("GENERIC_REPLAY_FAILED:#{error.class}")
      end

      def bound_service_operation(service, type_name, methods)
        return [nil, nil, nil] unless service.is_a?(Hash) && service['operation'].is_a?(String)
        implementation = service.dig('implementations', type_name, service['operation'])
        return [nil, nil, nil] unless implementation.is_a?(Hash)
        target = implementation.dig('source_binding', 'target')
        method = methods.find { |candidate| candidate[:target] == target && %w[verified total].include?(candidate[:mode]) }
        contract = service.dig('operations', service['operation'])
        return [nil, nil, nil] unless method && contract.is_a?(Hash)
        [method, implementation, contract]
      end

      def source_binding(method, source_digest)
        contract = { target: method[:target], params: method[:params], return_type: method[:return_type], clauses: method[:clauses] }
        { target: method[:target], source_digest: source_digest,
          body_digest: Digest::SHA256.hexdigest(method[:body].to_s.b),
          contract_digest: Digest::SHA256.hexdigest(JSON.generate(contract)),
          source_body: method[:body].to_s, parameter_names: method[:params].map { |parameter| parameter[:name] } }
      end

      def source_contract_matches?(operation, method, variable, concrete)
        return false unless operation.is_a?(Hash)
        expected_params = method[:params].map { |parameter| { 'name' => parameter[:name], 'type' => parameter[:type] } }
        declared_params = Array(operation['parameters']).map do |parameter|
          { 'name' => parameter['name'], 'type' => parameter['type'].to_s.gsub(/\b#{Regexp.escape(variable)}\b/, concrete) }
        end
        return false unless declared_params == expected_params
        return false unless operation['return_type'].to_s.gsub(/\b#{Regexp.escape(variable)}\b/, concrete) == method[:return_type]
        requires = method[:clauses].select { |clause| clause[:kind] == 'requires' }.map { |clause| clause[:text] }
        ensures = method[:clauses].select { |clause| clause[:kind] == 'ensures' }.map { |clause| clause[:text] }
        return false unless operation['requires'] == requires && operation['ensures'] == ensures
        effects = { 'reads' => [], 'writes' => [], 'fails' => [] }
        method[:clauses].each do |clause|
          next unless effects.key?(clause[:kind])
          effects[clause[:kind]] = clause[:text] == 'none' ? [] : clause[:text].to_s.split(',').map(&:strip).sort
        end
        canonical(operation['effects']) == canonical(effects)
      end

      def operation_contract_matches?(operation, contract, variable, concrete)
        substituted = substitute(contract, variable, concrete)
        %w[parameters return_type requires ensures effects].all? do |field|
          canonical(operation[field]) == canonical(substituted[field])
        end
      end

      def substitute(value, variable, concrete)
        case value
        when String then variable ? value.gsub(/\b#{Regexp.escape(variable)}\b/, concrete) : value
        when Array then value.map { |item| substitute(item, variable, concrete) }
        when Hash then value.to_h { |key, item| [key, substitute(item, variable, concrete)] }
        else value
        end
      end

      def exact_law_source(evidence, operation_name, type_name, binding)
        return nil unless type_name == 'Integer' && operation_name == 'compare' && evidence.is_a?(Hash)
        return nil unless evidence['laws'] == %w[reflexivity transitivity]
        function = evidence['lean_function'].to_s
        return nil unless function.match?(/\Arubyvow_compare_[A-Z][A-Za-z0-9_]*\z/)
        expression = source_expression(binding['source_body'], binding['parameter_names'])
        return nil unless expression
        <<~LEAN
          #{evidence.fetch('lean_source')}
          theorem rubyvow_required_source_model (x y : Int) : #{function} x y = (#{expression}) := by
            unfold #{function}
            omega
          theorem rubyvow_required_reflexivity (x : Int) : #{function} x x = 0 := by
            exact rubyvow_law_reflexivity x
          theorem rubyvow_required_transitivity (x y z : Int)
              (hxy : #{function} x y ≤ 0) (hyz : #{function} y z ≤ 0) : #{function} x z ≤ 0 := by
            exact rubyvow_law_transitivity x y z hxy hyz
        LEAN
      end

      def source_expression(source, parameter_names)
        return nil unless parameter_names.is_a?(Array) && parameter_names.length == 2 && parameter_names.uniq.length == 2
        return nil unless parameter_names.all? { |name| name.to_s.match?(/\A[a-z_]\w*\z/) }
        left_name, right_name = parameter_names
        parsed = Prism.parse(source.to_s)
        return nil unless parsed.success? && parsed.value.statements.body.length == 1
        translate = lambda do |node|
          if node.is_a?(Prism::ParenthesesNode)
            inner = node.body
            node = inner.is_a?(Prism::StatementsNode) ? inner.body.first : inner
          end
          if node.is_a?(Prism::CallNode) && node.receiver.nil? && node.arguments.nil?
            { left_name => 'x', right_name => 'y' }[node.name.to_s]
          elsif node.is_a?(Prism::CallNode) && node.name == :-@ && node.receiver
            nested = translate.call(node.receiver)
            nested && "(-#{nested})"
          elsif node.is_a?(Prism::CallNode) && node.receiver && node.arguments&.arguments&.length == 1 && %w[+ -].include?(node.name.to_s)
            lhs = translate.call(node.receiver)
            rhs = translate.call(node.arguments.arguments.first)
            lhs && rhs ? "(#{lhs} #{node.name} #{rhs})" : nil
          else
            nil
          end
        end
        translate.call(parsed.value.statements.body.first)
      rescue StandardError
        nil
      end

      def service_obligation_rows(method, variable, type_name, service, contract, operation, binding, lean_source, lean, policy_digest)
        evidence = { 'service' => service['name'], 'operation' => service['operation'], 'type' => type_name,
          'instantiated_contract' => contract, 'effects' => operation['effects'], 'termination' => operation['termination'],
          'laws' => operation.dig('law_evidence', 'laws'), 'lean_source' => lean_source, 'lean_valid' => true,
          'used_axioms' => lean[:used_axioms] || [], 'approved_axiom_types' => lean[:approved_axiom_types] || {},
          'obligation_classes' => SERVICE_CLASSES, 'artifact_digest' => Digest::SHA256.hexdigest(lean_source.b),
          'source_binding' => binding }
        SERVICE_CLASSES.map do |kind|
          { 'id' => "#{method[:target]}[#{type_name}]:#{kind}",
            'claim' => "#{variable}=#{type_name} satisfies the #{service['name']} #{kind} obligation",
            'status' => 'CONDITIONAL', 'scope' => SERVICE_SCOPE, 'requested_scope' => SERVICE_SCOPE,
            'backend' => 'lean', 'assurance' => 'kernel_checked_instantiated_service', 'basis' => 'conditional',
            'axioms' => lean[:used_axioms] || [], 'assumptions' => [
              'service implementation and its precondition/guarantee evidence are bound to the supplied implementation manifest',
              'the explicit Lean law proof applies to this concrete type and its equality or ordering operation'],
            'trusted_components' => ['RubyVow generic service adapter', 'parsed concrete implementation source', 'Lean kernel'],
            'dependency_ids' => [], 'source_digest' => policy_digest,
            'artifact_digest' => evidence['artifact_digest'], 'evidence' => evidence, 'counterexample' => nil,
            'reason_codes' => ['GENERIC_SERVICE_EXPLICIT_EVIDENCE_TCB'] }
        end
      end

      def unknown_service_row(method, variable, type_name, service_name, reason, policy_digest)
        { 'id' => "#{method[:target]}[#{type_name}]:service",
          'claim' => "#{variable}=#{type_name} satisfies the #{service_name} service obligation",
          'status' => 'UNKNOWN', 'scope' => SERVICE_SCOPE, 'requested_scope' => SERVICE_SCOPE,
          'backend' => 'lean', 'assurance' => 'unknown', 'basis' => nil, 'axioms' => [],
          'assumptions' => [], 'trusted_components' => ['RubyVow generic service adapter', 'parsed concrete implementation source', 'Lean kernel'], 'dependency_ids' => [],
          'source_digest' => policy_digest, 'artifact_digest' => nil, 'evidence' => nil,
          'counterexample' => nil, 'reason_codes' => [reason] }
      end

      def missing_instantiation_row(method, variable, policy_digest)
        { 'id' => "#{method[:target]}[#{variable}]:generic_service",
          'claim' => 'type variable has no concrete service instantiation in the manifest',
          'status' => 'UNKNOWN', 'scope' => SERVICE_SCOPE, 'requested_scope' => SERVICE_SCOPE,
          'backend' => 'none', 'assurance' => 'unknown', 'basis' => nil, 'axioms' => [],
          'assumptions' => [], 'trusted_components' => [], 'dependency_ids' => [],
          'source_digest' => policy_digest, 'artifact_digest' => nil, 'evidence' => nil,
          'counterexample' => nil, 'reason_codes' => ['GENERIC_SERVICE_INSTANTIATION_MISSING'] }
      end

      def stale_binding_row(method, type_name, policy_digest)
        { 'id' => "#{method[:target]}[#{type_name}]:generic_service",
          'claim' => 'service evidence is not bound to the parsed concrete implementation',
          'status' => 'UNKNOWN', 'scope' => SERVICE_SCOPE, 'requested_scope' => SERVICE_SCOPE,
          'backend' => 'none', 'assurance' => 'unknown', 'basis' => nil, 'axioms' => [],
          'assumptions' => [], 'trusted_components' => [], 'dependency_ids' => [],
          'source_digest' => policy_digest, 'evidence' => nil, 'counterexample' => nil,
          'reason_codes' => ['GENERIC_SERVICE_IMPLEMENTATION_BINDING_MISMATCH'] }
      end

      def specialized_method_rows(method, variable, type_name, path, policy_digest, source, backend: nil)
        specialized = Marshal.load(Marshal.dump(method))
        specialized[:target] = "#{method[:target]}[#{type_name}]"
        specialized[:params].each { |parameter| parameter[:type] = parameter[:type].gsub(/\b#{Regexp.escape(variable)}\b/, type_name) }
        specialized[:return_type] = specialized[:return_type].gsub(/\b#{Regexp.escape(variable)}\b/, type_name)
        specialized[:clauses].each do |clause|
          clause[:text] = clause[:text].gsub(/\b#{Regexp.escape(variable)}\b/, type_name) if clause[:text].is_a?(String)
        end
        specialized[:type_parameters] = []
        specialized[:service_constraints] = []
        checker_source = begin
          Build.erase(path, source, File.basename(path).sub(/\.rbv\z/, '.rb')).first
        rescue StandardError
          nil
        end
        result = Checker.new(specialized, policy_digest, path, source: checker_source,
          backend: backend&.to_sym).run
        result[:obligations].map do |item|
          copy = stringify(item)
          copy['id'] = "#{copy['id']}[generic:#{type_name}]"
          copy['claim'] = "#{variable}=#{type_name}: #{copy['claim']}"
          copy['source_digest'] = policy_digest
          copy
        end
      end

      def manifest_matches?(manifest, expected)
        return false unless manifest.is_a?(Array) && manifest.length == expected.length
        actual = manifest.map { |item| [File.expand_path(item['path'].to_s), item['digest'].to_s] }.sort
        actual == expected.sort
      end

      def validate_unknown_report(report, source_path, input_rows, expected, reason)
        expected_policy_digest = input_rows.length == 1 ? input_rows.first.last :
          Digest::SHA256.hexdigest(input_rows.sort_by(&:first).map { |path, sha| "#{path}\0#{sha}" }.join("\n"))
        return reject('GENERIC_INPUT_MANIFEST_MISMATCH') unless report['policy_digest'] == expected_policy_digest && manifest_matches?(report['input_manifest'], input_rows)
        actual = Array(report['obligations']).select { |item| item.is_a?(Hash) && item['scope'] == SERVICE_SCOPE }
        return reject('GENERIC_SERVICE_OBLIGATION_COVERAGE') unless actual.map { |item| item['id'] }.sort == expected.map { |item| item['id'] }.sort
        expected.each do |item|
          found = actual.find { |candidate| candidate['id'] == item['id'] }
          return reject("GENERIC_SERVICE_UNKNOWN_ROW_MISMATCH:#{item['id']}") if claim_field_mismatch(found, item)
          return reject("GENERIC_SERVICE_UNKNOWN_EVIDENCE_FORGED:#{item['id']}") unless found['evidence'].nil? && found['artifact_digest'].nil?
          return reject("GENERIC_SERVICE_REFERENCE_MISMATCH:#{item['id']}") unless proof_reference_matches?(report, found, expected_policy_digest)
        end
        return reject('GENERIC_REPORT_PROMOTION') if report['status'] == 'PROVED'
        { valid: true, decision: 'UNKNOWN', errors: [reason], expected_obligations: expected,
          checked_keys: [] }
      end

      def missing_manifest_row(method, source_digest)
        { 'id' => "#{method[:target]}:generic_instantiation",
          'claim' => 'each constrained type variable is checked for every concrete instantiation',
          'status' => 'UNKNOWN', 'scope' => SERVICE_SCOPE, 'requested_scope' => SERVICE_SCOPE,
          'backend' => 'none', 'assurance' => 'unknown', 'basis' => nil, 'axioms' => [],
          'assumptions' => [], 'trusted_components' => [], 'dependency_ids' => [],
          'source_digest' => source_digest, 'evidence' => nil, 'counterexample' => nil,
          'reason_codes' => ['GENERIC_SERVICE_MANIFEST_MISSING'] }
      end

      def proof_reference_matches?(report, obligation, policy_digest)
        return false unless obligation['source_digest'] == policy_digest
        ref = Array(report['proof_ref']).find { |item| item.is_a?(Hash) && item['obligation_id'] == obligation['id'] }
        return false unless ref && ref['artifact_digest'] == obligation['artifact_digest']
        return obligation['status'] == 'UNKNOWN' if obligation['artifact_digest'].nil?
        source = obligation.dig('evidence', 'lean_source')
        source.is_a?(String) && obligation['artifact_digest'] == Digest::SHA256.hexdigest(source.b)
      end

      def claim_field_mismatch(actual, expected)
        %w[id claim scope requested_scope backend assurance basis axioms assumptions trusted_components dependency_ids
           source_digest artifact_digest reason_codes counterexample].find do |field|
          canonical(actual[field]) != canonical(expected[field])
        end
      end

      def hash_field_mismatch(actual, expected)
        return nil if actual.nil? && expected.nil?
        return 'shape' unless actual.is_a?(Hash) && expected.is_a?(Hash)
        (actual.keys | expected.keys).map(&:to_s).sort.reject { |field| field == 'approved_axiom_types' }.find do |field|
          canonical(actual[field] || actual[field.to_sym]) != canonical(expected[field] || expected[field.to_sym])
        end
      end

      def canonical(value)
        case value
        when Hash then value.to_h { |key, item| [key.to_s, canonical(item)] }.sort.to_h
        when Array then value.map { |item| canonical(item) }
        else value
        end
      end

      def stringify(value)
        case value
        when Hash then value.to_h { |key, item| [key.to_s, stringify(item)] }
        when Array then value.map { |item| stringify(item) }
        else value
        end
      end

      def reject(code)
        { valid: false, decision: 'REJECTED', errors: [code], expected_obligations: [], checked_keys: [] }
      end

      def unknown(code)
        { valid: true, decision: 'UNKNOWN', errors: [code], expected_obligations: [], checked_keys: [] }
      end
    end
  end
end
