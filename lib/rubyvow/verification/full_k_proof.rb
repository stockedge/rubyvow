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

      def prove(path)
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
        results = methods.map { |method| prove_method(source, path, method) }
        return rejected('SOURCE_CHANGED_DURING_PROOF', 'source bytes changed while proof was being produced') unless Digest::SHA256.file(path).hexdigest == Digest::SHA256.hexdigest(source_bytes)
        failed = results.reject { |item| item[:status] == 'PROVED' }
        return { status: 'REJECTED', complete: false, independent_checker: true,
          promotion_eligible: false, targets: targets, methods: results,
          errors: failed.flat_map { |item| item[:errors] } } unless failed.empty?

        { status: 'PROVED', complete: true, independent_checker: true,
          replay_result: 'PROVED', promotion_eligible: false, targets: targets,
          source_digest: Digest::SHA256.hexdigest(source_bytes), methods: results,
          proof_digest: Digest::SHA256.hexdigest(results.map { |item| item[:proof_digest] }.join("\n")),
          tcb: %w[Prism RubyVow.KCorrespondence RubyVow.PrismBridge Lean.kernel CRuby.parser_model], errors: [] }
      rescue StandardError => error
        rejected('FULL_K_PROOF_FAILED', "#{error.class}: #{error.message}")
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

      def prove_method(source, path, method)
        unsupported = validate_method(method)
        return method_result(method, 'OUTSIDE_K', nil, [unsupported]) if unsupported

        translated = KCorrespondence.new.check_frontend(source, target: method[:target], path: path)
        unless translated[:status] == 'CONDITIONAL' && translated[:obligations].length == 1
          return method_result(method, 'REJECTED', nil, Array(translated[:errors]).map { |item| item[:code] || item[:message] })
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
          record_declarations: translation.fetch(:record_declarations),
          declared_exceptions: translation.fetch(:declared_exceptions),
          parameter_types: translation.fetch(:parameter_types))
        unless bridge[:status] == 'KERNEL_CHECKED' && bridge[:valid] == true && bridge[:promotion_eligible] == false
          return method_result(method, 'REJECTED', nil,
            Array(bridge[:errors]).map { |item| item[:code] || item['code'] || item[:message] || item['message'] })
        end

        return method_result(method, 'NOT_PROVED', nil, ['NONVACUOUS_DOMAIN_NOT_ESTABLISHED']) unless
          find_witness(method[:params].map { |item| item[:name] }, method[:clauses].select { |item| item[:kind] == 'requires' }.map { |item| item[:text] })

        proof = emit_proof(method, source_tree, ir_tree, emitted)
        checked = Lean.new.check(proof, timeout_seconds: 90)
        unless checked[:valid]
          return method_result(method, 'NOT_PROVED', nil, ['LEAN_KERNEL_REJECTED'])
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
        values = (-8..8).to_a
        values.repeated_permutation(params.length).find do |tuple|
          environment = params.zip(tuple).to_h
          expressions.all? { |expression| expression.evaluate(environment) == true }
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
