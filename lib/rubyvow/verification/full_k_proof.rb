# frozen_string_literal: true

require 'digest'
require 'json'
require_relative '../frontend/source'
require_relative '../ir/expression'
require_relative '../ir/ruby_flow'
require_relative 'k_correspondence'
require_relative 'lean'

module RubyVow
  module Verification
    # Independent, bounded proof producer for the total integer expression K
    # subset. It reparses the contract, asks KCorrespondence to reconstruct the
    # source/IR/Ruby terms, and emits a Lean certificate consumed by
    # fullK_accept_sound. A successful result is a proof result only; it does
    # not carry approval or release-promotion authority.
    module FullKProof
      module_function

      DEFAULT_LEAN_TIMEOUT_SECONDS = 90
      MAX_LOCAL_LEAN_TIMEOUT_SECONDS = 600

      def prove(path, lean_timeout_seconds: nil)
        timeout = resolve_lean_timeout(lean_timeout_seconds)
        source_stat = File.lstat(path)
        return rejected('SOURCE_FILE_INVALID', 'source must be a non-symlink regular file') unless source_stat.file? && !source_stat.symlink?
        source_bytes = File.binread(path)
        source = source_bytes.dup.force_encoding(Encoding::UTF_8)
        return rejected('SOURCE_ENCODING', 'source is not valid UTF-8') unless source.valid_encoding?
        prism_inventory = prism_contract_inventory(source)
        frontend = Frontend::Source.new(path, source).parse
        return rejected('SOURCE_PARSE', frontend.errors.map { |item| item[:code] }.join(',')) unless frontend.errors.empty?
        methods = frontend.methods.select { |method| %w[verified total].include?(method[:mode]) }
        return rejected('TARGET_COVERAGE', 'proof producer requires at least one verified target') if methods.empty?

        targets = methods.map { |method| method[:target] }
        return rejected('TARGET_COVERAGE', 'targets must be unique') unless targets.uniq.length == targets.length
        expected_inventory = methods.to_h do |method|
          [method[:target], {
            clauses: method[:clauses].reject { |item| item[:kind] == 'pure' }.map { |item| [item[:kind], item[:text]] },
            singleton: method[:singleton],
            params: method[:params].map { |item| [item[:name], item[:type]] },
            return_type: method[:return_type], body: method[:body].strip
          }]
        end
        return rejected('PRISM_SPEC_MISMATCH', 'raw Prism target, receiver, signature, clauses, or body differs from the frontend-derived proof input') unless
          prism_inventory == expected_inventory
        results = methods.map { |method| prove_method(source, path, method, lean_timeout_seconds: timeout.fetch(:seconds)) }
        results.each { |result| result[:proof_environment] = timeout }
        return rejected('SOURCE_CHANGED_DURING_PROOF', 'source bytes changed while proof was being produced') unless Digest::SHA256.file(path).hexdigest == Digest::SHA256.hexdigest(source_bytes)
        failed = results.reject { |item| item[:status] == 'PROVED' }
        return { status: failed.any? { |item| item[:status] == 'UNKNOWN' } ? 'UNKNOWN' : 'REJECTED', complete: false, independent_checker: true,
          promotion_eligible: false, targets: targets, methods: results,
          proof_environment: timeout,
          errors: failed.flat_map { |item| item[:errors] } } unless failed.empty?

        { status: 'PROVED', complete: true, independent_checker: true,
          replay_result: 'PROVED', promotion_eligible: false, targets: targets,
          source_digest: Digest::SHA256.hexdigest(source_bytes), methods: results,
          proof_environment: timeout,
          proof_digest: Digest::SHA256.hexdigest(results.map { |item| item[:proof_digest] }.join("\n")),
          tcb: %w[Prism RubyVow.FullKProof.contract_encoder RubyVow.KCorrespondence RubyVow.PrismBridge Lean.kernel CRuby.parser_model], errors: [] }
      rescue StandardError => error
        rejected(error.message.start_with?('LEAN_TIMEOUT_INVALID:') ? 'LEAN_TIMEOUT_INVALID' : 'FULL_K_PROOF_FAILED', error.message)
      end

      def resolve_lean_timeout(explicit, environment: ENV)
        value = explicit
        source = 'explicit'
        if value.nil?
          value = environment['RUBYVOW_LEAN_TIMEOUT_SECONDS']
          source = 'environment' if value && !value.empty?
        end
        return { seconds: DEFAULT_LEAN_TIMEOUT_SECONDS, source: 'default' } if value.nil? || value == ''

        seconds = value.is_a?(Integer) ? value : Integer(value, 10)
        unless seconds.between?(DEFAULT_LEAN_TIMEOUT_SECONDS, MAX_LOCAL_LEAN_TIMEOUT_SECONDS)
          raise ArgumentError, "LEAN_TIMEOUT_INVALID: expected #{DEFAULT_LEAN_TIMEOUT_SECONDS}..#{MAX_LOCAL_LEAN_TIMEOUT_SECONDS} seconds"
        end
        { seconds: seconds, source: source }
      rescue ArgumentError => error
        raise if error.message.start_with?('LEAN_TIMEOUT_INVALID:')
        raise ArgumentError, "LEAN_TIMEOUT_INVALID: timeout must be an integer (#{error.message})"
      end

      # Assemble a separate schema-3 proof report from the trusted proof path
      # and freshly generated Core translation material. Core's report and
      # status are left untouched; this report is eligible only for subsequent
      # protected approval and independent replay.
      def release_report(path, repository_root: File.expand_path('../../..', __dir__))
        require_relative '../core' unless defined?(RubyVow::Core)
        root = File.realpath(repository_root)
        source_path = File.realpath(path)
        return rejected('SOURCE_OUTSIDE_REPOSITORY', 'release proof source must be inside repository root') unless source_path.start_with?(root + File::SEPARATOR)
        proof = prove(source_path)
        return proof unless proof[:status] == 'PROVED' && proof[:complete] == true

        raw = Core.check(source_path)
        return rejected('CORE_TRANSLATION_UNAVAILABLE', 'Core did not produce complete translation material') unless
          raw.is_a?(Hash) && raw[:errors].empty? && raw[:translation_checks].length == proof[:targets].length
        proof_by_target = proof[:methods].to_h { |item| [item[:target], item] }
        obligations = raw[:obligations].map do |obligation|
          target = obligation[:id].to_s.split(':ensures:', 2).first
          method_proof = proof_by_target[target]
          return rejected('PROOF_OBLIGATION_COVERAGE', "no trusted proof for #{obligation[:id]}") unless method_proof && method_proof[:status] == 'PROVED'
          ordinal = obligation[:id].split(':ensures:', 2).last.to_i
          return rejected('PROOF_OBLIGATION_COVERAGE', "invalid obligation ordinal #{obligation[:id]}") unless ordinal.positive?
          evidence = (obligation[:evidence] || {}).merge(
            lean_source: method_proof.fetch(:proof), lean_valid: true,
            used_axioms: method_proof.fetch(:used_axioms),
            approved_axiom_types: Verification::Lean::APPROVED_AXIOM_TYPES,
            proof_producer: 'full_k_accept_sound', full_k_proof_digest: method_proof.fetch(:proof_digest))
          obligation.merge(status: 'PROVED', backend: 'lean', assurance: 'full_k_accept_sound_kernel_proof',
            basis: 'relative_to_tcb', evidence: evidence,
            axioms: method_proof.fetch(:used_axioms),
            artifact_digest: Digest::SHA256.hexdigest(method_proof.fetch(:proof)))
        end
        targets = raw[:target]
        return rejected('PROOF_TARGET_COVERAGE', 'trusted proof targets differ from Core targets') unless targets.sort == proof[:targets].sort
        checks = raw[:translation_checks].map do |check|
          method_proof = proof_by_target.fetch(check[:target])
          check.merge(status: 'PROVED', full_k_proof_digest: method_proof.fetch(:proof_digest),
            bridge_status: method_proof.fetch(:bridge_status))
        end
        manifest_path = source_path.delete_prefix(root + File::SEPARATOR).tr('\\', '/')
        ids = obligations.map { |item| item[:id] }
        report = raw.merge(
          run_id: Digest::SHA256.hexdigest("#{source_path}\0#{proof[:proof_digest]}\0#{raw[:checker_digest]}")[0, 24],
          input_manifest: [{ path: manifest_path, digest: proof[:source_digest] }],
          obligations: obligations, expected_keys: ids, checked_keys: ids,
          proof_ref: obligations.map { |item| { obligation_id: item[:id], artifact_digest: item[:artifact_digest] } },
          status: 'PROVED', errors: [], translation_checks: checks,
          translation_proved: true, translation_complete: true,
          independent_checker: true, complete: true, replay_result: 'PROVED',
          promotion_eligible: false,
          full_k_proof: proof,
          tcb: (Array(raw[:tcb]) + Array(proof[:tcb])).uniq)
        report
      rescue Errno::ENOENT, ArgumentError => error
        rejected('RELEASE_REPORT_FAILED', error.message)
      end

      def prism_contract_inventory(source)
        parsed = Prism.parse(source)
        raise ArgumentError, 'PRISM_PARSE_FAILED' unless parsed.value
        inventory = {}
        visit = lambda do |node, namespace|
          return unless node.respond_to?(:type)
          if node.type == :class_node
            name = node.constant_path.location.slice
            nested = namespace.empty? ? name : "#{namespace}::#{name}"
            visit.call(node.body, nested)
            return
          end
          if node.type == :call_node && %i[verified total].include?(node.name)
            definition = node.arguments&.arguments&.find { |child| child.type == :def_node }
            if definition
              receiver = definition.receiver&.location&.slice
              separator = receiver ? '.' : '#'
              target = [namespace.empty? ? nil : namespace, separator, definition.name].compact.join
              clauses = []
              walk = lambda do |child|
                return unless child.respond_to?(:type)
                if child.type == :call_node && %i[requires ensures].include?(child.name)
                  clauses << [child.name.to_s, child.arguments.location.slice.strip]
                else
                  child.compact_child_nodes.each { |nested| walk.call(nested) } if child.respond_to?(:compact_child_nodes)
                end
              end
              walk.call(definition.body)
              params = prism_parameter_inventory(definition.parameters)
              return :invalid unless params
              body_statements = Array(definition.body&.body).compact
              return :invalid unless body_statements.length == 1 && body_statements.first.is_a?(Prism::LambdaNode)
              lambda_body = body_statements.first
              return_type = Array(lambda_body.parameters&.parameters&.requireds).map do |parameter|
                parameter.name.to_s
              end
              return :invalid unless return_type.length == 1
              statements = Array(lambda_body.body&.body).compact
              executable = statements.reject do |statement|
                statement.is_a?(Prism::CallNode) &&
                  (%i[pure requires ensures decreases fails no_raise].include?(statement.name) || statement.name == :ensures_on)
              end
              return :invalid unless executable.length == 1
              body = executable.first.location.slice.strip
              return :duplicate if inventory.key?(target)
              inventory[target] = {
                clauses: clauses, singleton: !receiver.nil?, params: params,
                return_type: return_type.first, body: body
              }
              return
            end
          end
          node.compact_child_nodes.each { |child| visit.call(child, namespace) } if node.respond_to?(:compact_child_nodes)
        end
        parsed.value.compact_child_nodes.each { |node| visit.call(node, '') }
        inventory
      end

      def prism_parameter_inventory(parameters)
        return [] unless parameters
        return nil unless Array(parameters.requireds).empty? && Array(parameters.optionals).empty? &&
          Array(parameters.posts).empty? && parameters.rest.nil? && parameters.keyword_rest.nil? && parameters.block.nil?

        Array(parameters.keywords).map do |parameter|
          return nil unless parameter.is_a?(Prism::OptionalKeywordParameterNode) && parameter.value
          type_node = parameter.value
          type = if type_node.is_a?(Prism::ConstantReadNode)
                   type_node.name.to_s
                 elsif type_node.is_a?(Prism::ConstantPathNode)
                   type_node.location.slice
                 end
          return nil unless type
          [parameter.name.to_s, type]
        end
      end

      def prove_method(source, path, method, lean_timeout_seconds: DEFAULT_LEAN_TIMEOUT_SECONDS)
        unsupported = validate_method(method)
        return method_result(method, 'OUTSIDE_K', nil, [unsupported]) if unsupported

        translated = KCorrespondence.new.check_frontend(source, target: method[:target], path: path,
          lean_timeout_seconds: lean_timeout_seconds)
        unless translated[:status] == 'CONDITIONAL' && translated[:obligations].length == 1
          codes, diagnostics = translation_failure_details(translated)
          status = codes.include?('LEAN_TIMEOUT') || codes.include?('LEAN_UNAVAILABLE') ? 'UNKNOWN' : 'REJECTED'
          return method_result(method, status, nil, codes, diagnostics: diagnostics)
        end
        translation = translated[:obligations].first.fetch(:evidence)
        source_tree = translation.fetch(:source_k_tree)
        ir_tree = translation.fetch(:reparsed_ir_tree)
        emitted = translation.fetch(:emitted_ruby)
        return method_result(method, 'REJECTED', nil, ['TRANSLATION_BYTES_INVALID']) unless
          Digest::SHA256.hexdigest(emitted) == translation.fetch(:emitted_ruby_digest) &&
          translation.fetch(:emitted_ruby_reparsed) == true

        bridge = PrismBridge.check_artifacts(
          source_ruby: translation.fetch(:translation_source_ruby), generated_ruby: emitted,
          emitted_target: translation.fetch(:emitted_target),
          translation_node_certificate: translation.fetch(:translation_node_certificate),
          source_k_tree: source_tree, reparsed_ir_tree: ir_tree,
          coverage_certificate: translation.fetch(:translation_coverage_certificate),
          source_rubyv: translation[:source_rubyv],
          record_declarations: translation.fetch(:record_declarations),
          declared_exceptions: translation.fetch(:declared_exceptions),
          parameter_types: translation.fetch(:parameter_types), timeout_seconds: lean_timeout_seconds)
        unless bridge[:status] == 'KERNEL_CHECKED' && bridge[:valid] == true && bridge[:promotion_eligible] == false
          errors = Array(bridge[:errors])
          codes = errors.map { |item| item[:code] || item['code'] || item[:message] || item['message'] }.compact
          diagnostics = errors.filter_map do |item|
            code = item[:code] || item['code']
            next unless %w[LEAN_BRIDGE_REJECTED LEAN_UNAVAILABLE].include?(code)
            sanitized_lean_diagnostic(item[:message] || item['message'])
          end
          status = diagnostics.include?('LEAN_TIMEOUT') || diagnostics.include?('LEAN_UNAVAILABLE') ? 'UNKNOWN' : 'REJECTED'
          return method_result(method, status, nil, codes.empty? ? ['K_BRIDGE_REJECTED'] : codes, diagnostics: diagnostics)
        end

        return method_result(method, 'NOT_PROVED', nil, ['NONVACUOUS_DOMAIN_NOT_ESTABLISHED']) unless
          find_witness(method[:params], method[:clauses].select { |item| item[:kind] == 'requires' }.map { |item| item[:text] })

        proof = method[:return_type] == 'Bool' ? emit_boolean_proof(method, source_tree, ir_tree) : emit_proof(method, source_tree, ir_tree, emitted)
        checked = Lean.new.check(proof, timeout_seconds: lean_timeout_seconds)
        unless checked[:valid]
          diagnostic = sanitized_lean_diagnostic(checked[:output])
          status = diagnostic == 'LEAN_TIMEOUT' || diagnostic == 'LEAN_UNAVAILABLE' ? 'UNKNOWN' : 'NOT_PROVED'
          return method_result(method, status, nil, [diagnostic == 'LEAN_TIMEOUT' ? 'LEAN_TIMEOUT' : 'LEAN_KERNEL_REJECTED'], diagnostics: [diagnostic].compact)
        end
        method_result(method, 'PROVED', proof, [],
          source_k_digest: Digest::SHA256.hexdigest(JSON.generate(source_tree)),
          ir_digest: Digest::SHA256.hexdigest(JSON.generate(ir_tree)),
          emitted_ruby_digest: Digest::SHA256.hexdigest(emitted),
          bridge_status: bridge[:status], bridge_digest: bridge[:lean_source_digest],
          used_axioms: checked[:used_axioms] || [])
      end

      def validate_method(method)
        return 'STATIC_METHOD_REQUIRED' unless method[:class_name] && method[:singleton]
        return validate_boolean_method(method) if method[:return_type] == 'Bool' && method[:params].all? { |item| item[:type] == 'Bool' }
        return 'INTEGER_RETURN_REQUIRED' unless method[:return_type] == 'Integer'
        return 'INTEGER_PARAMETERS_REQUIRED' unless method[:params].all? { |item| item[:type] == 'Integer' }
        return 'POSTCONDITION_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'ensures' }
        return 'PRECONDITION_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'requires' }
        return 'UNSUPPORTED_CLAUSE' unless (method[:clauses].map { |item| item[:kind] } - %w[pure requires ensures]).empty?

        names = method[:params].map { |item| item[:name] }
        (method[:clauses].reject { |item| item[:kind] == 'pure' }).each do |clause|
          expression = IR::Expression.new(clause[:text])
          allowed = names + (clause[:kind] == 'ensures' ? ['result'] : [])
          found = variables(expression.tree)
          return 'CONTRACT_FREE_VARIABLE' unless (found - allowed).empty?
          environment = names.to_h { |name| [name, :integer] }
          environment['result'] = :integer if clause[:kind] == 'ensures'
          return 'CONTRACT_TYPE_UNSUPPORTED' unless expression.inferred_type(expression.tree, environment) == :boolean
        end
        body = IR::Expression.new(method[:body])
        return 'BODY_FREE_VARIABLE' unless (variables(body.tree) - names).empty?
        return 'INTEGER_BODY_REQUIRED' unless body.inferred_type(body.tree, names.to_h { |name| [name, :integer] }) == :integer
        nil
      rescue IR::ParseError
        'UNSUPPORTED_EXPRESSION'
      end

      def validate_boolean_method(method)
        return 'BOOLEAN_PARAMETER_REQUIRED' if method[:params].empty?
        return 'POSTCONDITION_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'ensures' }
        return 'PRECONDITION_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'requires' }
        return 'UNSUPPORTED_CLAUSE' unless (method[:clauses].map { |item| item[:kind] } - %w[pure requires ensures]).empty?

        names = method[:params].map { |item| item[:name] }
        environment = names.to_h { |name| [name, :boolean] }
        (method[:clauses].reject { |item| item[:kind] == 'pure' }).each do |clause|
          expression = IR::Expression.new(clause[:text])
          allowed = names + (clause[:kind] == 'ensures' ? ['result'] : [])
          return 'CONTRACT_FREE_VARIABLE' unless (variables(expression.tree) - allowed).empty?
          typed_environment = environment.dup
          typed_environment['result'] = :boolean if clause[:kind] == 'ensures'
          return 'CONTRACT_TYPE_UNSUPPORTED' unless expression.inferred_type(expression.tree, typed_environment) == :boolean
          return 'CONTRACT_EXPRESSION_UNSUPPORTED' unless boolean_expression_supported?(expression.tree, typed_environment)
        end
        body = IR::Expression.new(method[:body])
        return 'BODY_FREE_VARIABLE' unless (variables(body.tree) - names).empty?
        return 'BOOLEAN_BODY_REQUIRED' unless body.inferred_type(body.tree, environment) == :boolean
        return 'BODY_EXPRESSION_UNSUPPORTED' unless boolean_expression_supported?(body.tree, environment)
        nil
      rescue IR::ParseError
        'UNSUPPORTED_EXPRESSION'
      end

      def boolean_expression_supported?(node, environment)
        case node[0]
        when :integer, :nil then false
        when :var
          %w[true false].include?(node[1]) || environment[node[1]] == :boolean
        when :unary
          node[1] == '!' && boolean_expression_supported?(node[2], environment)
        when :binary
          if %w[&& ||].include?(node[1])
            boolean_expression_supported?(node[2], environment) && boolean_expression_supported?(node[3], environment)
          elsif %w[== !=].include?(node[1])
            boolean_value_expression_supported?(node[2], environment) && boolean_value_expression_supported?(node[3], environment)
          else
            false
          end
        else false
        end
      end

      def boolean_value_expression_supported?(node, environment)
        case node[0]
        when :nil then true
        when :var then %w[true false].include?(node[1]) || environment[node[1]] == :boolean
        when :unary then node[1] == '!' && boolean_expression_supported?(node[2], environment)
        when :binary
          %w[&& ||].include?(node[1]) && boolean_expression_supported?(node[2], environment) && boolean_expression_supported?(node[3], environment) ||
            %w[== !=].include?(node[1]) && boolean_value_expression_supported?(node[2], environment) && boolean_value_expression_supported?(node[3], environment)
        else false
        end
      end

      def emit_boolean_proof(method, source_tree, ir_tree)
        root = File.expand_path('../../..', __dir__)
        semantics = File.read(File.join(root, 'lean', 'RubyVow', 'KSemantics.lean'), encoding: 'UTF-8')
        params = method[:params].map { |item| item[:name] }
        requires = method[:clauses].select { |item| item[:kind] == 'requires' }.map { |item| item[:text] }
        ensures = method[:clauses].select { |item| item[:kind] == 'ensures' }.map { |item| item[:text] }
        pre_prop = requires.map { |text| "((#{lean_boolean_contract(text, params)}) = true)" }.join(' ∧ ')
        post_prop = ensures.map { |text| "((#{lean_boolean_contract(text, params, result_name: 'result')}) = true)" }.join(' ∧ ')
        environment_bindings = params.map { |name| "(#{lean_string(name)}, .boolean #{name})" }.join(', ')
        existential = params.map { |name| "(#{name} : Bool)" }.join(' ')
        witness = find_witness(method[:params], requires)
        raise ArgumentError, 'NO_NONVACUOUS_INPUT' unless witness
        witness_pre = requires.map do |text|
          rendered = text.dup
          params.zip(witness).sort_by { |name, _value| -name.length }.each do |name, value|
            rendered = rendered.gsub(/\b#{Regexp.escape(name)}\b/, value ? 'true' : 'false')
          end
          "(#{lean_boolean_contract(rendered, [])} = true)"
        end.map { |term| "(#{term})" }.join(' ∧ ')
        witness_pre = 'True' if witness_pre.empty?
        witness_bindings = params.zip(witness).map { |name, value| "(#{lean_string(name)}, .boolean #{value ? 'true' : 'false'})" }.join(', ')
        source_term = PrismBridge.lean_k_control(source_tree)
        output_term = PrismBridge.lean_ir_control(ir_tree)
        generated = <<~LEAN
          set_option autoImplicit false
          open RubyVow RubyVow.Soundness
          def boolAt (environment : Environment) (name : String) : Bool :=
            match lookup environment name with
            | some (.boolean value) => value
            | _ => false
          def sourceTerm : KExpr := #{source_term}
          def outputTerm : IRExpr := #{output_term}
          def functions : StaticCall := fun _ _ => .invalid
          def isAdmitted (environment : Environment) : Prop := ∃ #{existential}, environment = [#{environment_bindings}]
          def precondition (environment : Environment) : Prop := #{pre_prop}
          def contractAllowed (environment : Environment) (outcome : Outcome) : Prop :=
            match outcome with
            | .normal (.boolean result) => #{post_prop}
            | _ => False
          def policy : FullKPolicy := { requiredTargets := [#{lean_string(method[:target])}], admitted := isAdmitted, requiresTotal := true }
          def contract : FullKContract := { pre := precondition, allowed := contractAllowed }
          def certificate : FullKCertificate functions policy sourceTerm contract outputTerm where
            targetKeys := [#{lean_string(method[:target])}]
            contractAllowed := by
              intro environment hadmitted hpre outcome observed
              rcases hadmitted with ⟨#{params.join(', ')}, henv⟩
              subst environment
              simp [observationsIR] at observed
              subst outcome
              simp_all [contract, contractAllowed, precondition, boolAt, lookup, evalIR, outputTerm, rubyTruthy]
            nonVacuous := by
              refine ⟨[#{witness_bindings}], ?_, ?_⟩
              · exact ⟨#{witness.map { |value| value ? 'true' : 'false' }.join(', ')}, rfl⟩
              · change #{witness_pre}
                simp
            totality := by
              intro environment _ _
              exact ⟨evalIR functions environment outputTerm, rfl⟩
          theorem accepted : fullKAccept policy sourceTerm contract outputTerm certificate = true := by rfl
          theorem full_proof : fullKCovers policy certificate ∧
              (∃ environment, policy.admitted environment ∧ contract.pre environment) ∧
              (∀ environment, policy.admitted environment → contract.pre environment →
                observationsK functions environment sourceTerm = observationsIR functions environment outputTerm ∧
                (∀ outcome, outcome ∈ observationsIR functions environment outputTerm → contract.allowed environment outcome) ∧
                (policy.requiresTotal = true → terminates functions environment outputTerm)) := by
            exact fullK_accept_sound functions policy sourceTerm contract outputTerm certificate accepted
        LEAN
        [semantics, generated].join("\n")
      end

      def emit_proof(method, source_tree, ir_tree, emitted)
        root = File.expand_path('../../..', __dir__)
        semantics = File.read(File.join(root, 'lean', 'RubyVow', 'KSemantics.lean'), encoding: 'UTF-8')
        params = method[:params].map { |item| item[:name] }
        requires = method[:clauses].select { |item| item[:kind] == 'requires' }.map { |item| item[:text] }
        ensures = method[:clauses].select { |item| item[:kind] == 'ensures' }.map { |item| item[:text] }
        pre_terms = requires.map { |text| lean_contract(text, params) }
        pre_prop = pre_terms.map { |term| "(#{term})" }.join(' ∧ ')
        pre_prop = 'True' if pre_prop.empty?
        parameter_pre_prop = requires.map { |text| IR::Expression.new(text).lean }.map { |term| "(#{term})" }.join(' ∧ ')
        parameter_pre_prop = 'True' if parameter_pre_prop.empty?
        post_terms = ensures.map { |text| lean_contract(text, params, result_name: 'result') }
        post_prop = post_terms.map { |term| "(#{term})" }.join(' ∧ ')
        env_bindings = params.map do |name|
          "(#{lean_string(name)}, .integer #{name})"
        end.join(', ')
        existential = params.map { |name| "(#{name} : Int)" }.join(' ')
        witness = find_witness(params, requires)
        raise ArgumentError, 'NO_NONVACUOUS_INPUT' unless witness
        witness_pre_prop = requires.map do |text|
          rendered = text.dup
          params.zip(witness).sort_by { |name, _value| -name.length }.each do |name, value|
            rendered = rendered.gsub(/\b#{Regexp.escape(name)}\b/, value.to_s)
          end
          IR::Expression.new(rendered).lean
        end.map { |term| "(#{term})" }.join(' ∧ ')
        witness_pre_prop = 'True' if witness_pre_prop.empty?
        witness_bindings = params.zip(witness).map { |name, value| "(#{lean_string(name)}, .integer (#{value}))" }.join(', ')
        k_term = PrismBridge.lean_k_control(source_tree)
        ir_term = PrismBridge.lean_ir_control(ir_tree)
        theorem_lines = ensures.each_with_index.map do |claim, index|
          formula = IR::Expression.new(claim.gsub(/\bresult\b/, "(#{method[:body]})")).lean
          "theorem rubyvow_post_#{index + 1} #{params.map { |name| "(#{name} : Int)" }.join(' ')} (hpre : #{pre_prop}) : #{formula} := by omega"
        end
        generated = <<~LEAN
          set_option autoImplicit false
          open RubyVow RubyVow.Soundness

          def sourceTerm : KExpr := #{k_term}
          def outputTerm : IRExpr := #{ir_term}
          def functions : StaticCall := fun _ _ => .invalid
          def isAdmitted (environment : Environment) : Prop := ∃ #{existential}, environment = [#{env_bindings}]
          def precondition (environment : Environment) : Prop := #{pre_prop}
          def contractAllowed (environment : Environment) (outcome : Outcome) : Prop :=
            match outcome with
            | .normal (.integer result) => #{post_prop}
            | _ => False
          def policy : FullKPolicy := {
            requiredTargets := [#{lean_string(method[:target])}], admitted := isAdmitted, requiresTotal := true
          }
          def contract : FullKContract := { pre := precondition, allowed := contractAllowed }
          def certificate : FullKCertificate functions policy sourceTerm contract outputTerm where
            targetKeys := [#{lean_string(method[:target])}]
            contractAllowed := by
              intro environment hadmitted hpre outcome observed
              rcases hadmitted with ⟨#{params.join(', ')}, henv⟩
              subst environment
              simp [observationsIR] at observed
              subst outcome
              simp [contract, contractAllowed, precondition, intAt, lookup, evalIR, outputTerm] at hpre ⊢
              omega
            nonVacuous := by
              refine ⟨[#{witness_bindings}], ?_, ?_⟩
              · exact ⟨#{witness.join(', ')}, rfl⟩
              · change #{witness_pre_prop}
                omega
            totality := by
              intro environment _ _
              exact ⟨evalIR functions environment outputTerm, rfl⟩
          theorem accepted : fullKAccept policy sourceTerm contract outputTerm certificate = true := by rfl
          theorem full_proof : fullKCovers policy certificate ∧
              (∃ environment, policy.admitted environment ∧ contract.pre environment) ∧
              (∀ environment, policy.admitted environment → contract.pre environment →
                observationsK functions environment sourceTerm = observationsIR functions environment outputTerm ∧
                (∀ outcome, outcome ∈ observationsIR functions environment outputTerm → contract.allowed environment outcome) ∧
                (policy.requiresTotal = true → terminates functions environment outputTerm)) := by
            exact fullK_accept_sound functions policy sourceTerm contract outputTerm certificate accepted
          #{theorem_lines.map { |line| line.sub("(hpre : #{pre_prop})", "(hpre : #{parameter_pre_prop})") }.join("\n")}
        LEAN
        [semantics, generated].join("\n")
      end

      def find_witness(params, requires)
        expressions = requires.map { |text| IR::Expression.new(text) }
        names = params.map { |parameter| parameter.is_a?(Hash) ? parameter[:name] : parameter }
        domains = params.map do |parameter|
          type = parameter.is_a?(Hash) ? parameter[:type] : 'Integer'
          case type
          when 'Bool' then [false, true]
          when 'Nil' then [nil]
          else (-8..8).to_a
          end
        end
        tuples = domains.reduce([[]]) { |prefixes, domain| prefixes.flat_map { |prefix| domain.map { |value| prefix + [value] } } }
        tuples.find do |tuple|
          environment = names.zip(tuple).to_h
          expressions.all? { |expression| expression.evaluate(environment) == true }
        end
      end

      def lean_boolean_contract(text, params, result_name: nil)
        tree = IR::Expression.new(text).tree
        environment = params.to_h { |parameter| [parameter.is_a?(Hash) ? parameter[:name] : parameter, :boolean] }
        environment[result_name] = :boolean if result_name
        lean_boolean_term(tree, environment, result_name: result_name)
      end

      def lean_boolean_term(node, environment, result_name: nil)
        case node[0]
        when :var
          if node[1] == 'true'
            'true'
          elsif node[1] == 'false'
            'false'
          elsif node[1] == result_name
            'result'
          elsif environment[node[1]] == :boolean
            "boolAt environment #{lean_string(node[1])}"
          else
            raise ArgumentError, "unsupported Boolean contract variable #{node[1]}"
          end
        when :unary
          raise ArgumentError, 'only Boolean negation is supported in Boolean contracts' unless node[1] == '!'
          "(!#{lean_boolean_term(node[2], environment, result_name: result_name)})"
        when :binary
          case node[1]
          when '&&'
            left = lean_boolean_term(node[2], environment, result_name: result_name)
            right = lean_boolean_term(node[3], environment, result_name: result_name)
            "(#{left} && #{right})"
          when '||'
            left = lean_boolean_term(node[2], environment, result_name: result_name)
            right = lean_boolean_term(node[3], environment, result_name: result_name)
            "(#{left} || #{right})"
          when '==' then "(decide (#{lean_boolean_value_term(node[2], environment, result_name: result_name)} = #{lean_boolean_value_term(node[3], environment, result_name: result_name)}))"
          when '!=' then "(!(decide (#{lean_boolean_value_term(node[2], environment, result_name: result_name)} = #{lean_boolean_value_term(node[3], environment, result_name: result_name)})))"
          else raise ArgumentError, "unsupported Boolean contract operator #{node[1]}"
          end
        else
          raise ArgumentError, "unsupported Boolean contract expression #{node[0]}"
        end
      end

      def lean_boolean_value_term(node, environment, result_name: nil)
        case node[0]
        when :nil then 'Value.nil'
        when :var
          if node[1] == 'true'
            'Value.boolean true'
          elsif node[1] == 'false'
            'Value.boolean false'
          elsif node[1] == result_name
            'Value.boolean result'
          elsif environment[node[1]] == :boolean
            "Value.boolean (boolAt environment #{lean_string(node[1])})"
          else
            raise ArgumentError, "unsupported Boolean contract value #{node[1]}"
          end
        when :unary
          raise ArgumentError, 'only Boolean negation is supported in Boolean contract values' unless node[1] == '!'
          "Value.boolean (!#{lean_boolean_term(node[2], environment, result_name: result_name)})"
        when :binary
          term = lean_boolean_term(node, environment, result_name: result_name)
          "Value.boolean #{term}"
        else
          raise ArgumentError, "unsupported Boolean contract value #{node[0]}"
        end
      end

      def variables(node)
        case node[0]
        when :var then %w[true false].include?(node[1]) ? [] : [node[1]]
        when :binary then variables(node[2]) + variables(node[3])
        when :unary then variables(node[2])
        else []
        end.uniq
      end

      def lean_contract(text, params, result_name: nil)
        names = params + (result_name ? [result_name] : [])
        expression = IR::Expression.new(text)
        tokens = expression.lean
        names.sort_by(&:length).reverse_each do |name|
          replacement = name == result_name ? name : "intAt environment #{lean_string(name)}"
          tokens = tokens.gsub(/\b#{Regexp.escape(name)}\b/, replacement)
        end
        tokens
      end

      def method_result(method, status, proof, errors, **details)
        { target: method[:target], status: status, proof: proof,
          proof_digest: proof && Digest::SHA256.hexdigest(proof), errors: errors }.merge(details)
      end

      def translation_failure_details(translated)
        errors = Array(translated[:errors])
        codes = errors.map { |item| item[:code] || item['code'] }.compact.map(&:to_s)
        diagnostics = errors.filter_map do |item|
          code = (item[:code] || item['code']).to_s
          message = item[:message] || item['message']
          next unless code.start_with?('LEAN_') || message.to_s.match?(/Lean timed out|Lean unavailable|process timed out/i)
          sanitized_lean_diagnostic(message || code)
        end
        Array(translated[:obligations]).each do |obligation|
          evidence = obligation[:evidence] || obligation['evidence'] || {}
          output = evidence[:lean_output] || evidence['lean_output']
          next unless output
          diagnostic = sanitized_lean_diagnostic(output)
          diagnostics << diagnostic if diagnostic
          codes << diagnostic if %w[LEAN_TIMEOUT LEAN_UNAVAILABLE].include?(diagnostic)
        end
        codes << 'K_TRANSLATION_UNKNOWN' if codes.empty?
        [codes.uniq, diagnostics.uniq]
      end

      def sanitized_lean_diagnostic(output)
        text = output.to_s
        return nil if text.empty?
        return 'LEAN_TIMEOUT' if text.match?(/Lean timed out|process timed out/i)
        return 'LEAN_UNAVAILABLE' if text.match?(/Lean unavailable|cannot execute Lean/i)
        error_line = text.lines.find { |line| line.include?('error:') }
        return "LEAN_ERROR: #{error_line[error_line.index('error:')..].strip[0, 200]}" if error_line
        'LEAN_CHECK_FAILED'
      end

      def rejected(code, message)
        { status: 'REJECTED', complete: false, independent_checker: true,
          promotion_eligible: false, targets: [], methods: [],
          errors: [{ code: code, message: message }] }
      end

      def lean_string(value)
        JSON.generate(value.to_s)
      end
    end
  end
end
