# frozen_string_literal: true

require 'digest'
require_relative '../analysis/yield_counts'
require_relative '../ir/ruby_flow'
require_relative '../build'

module RubyVow
  module Verification
    class Checker
      def initialize(method, source_digest, path, transaction_model: nil, transaction_input: nil, source: nil, backend: nil)
        @method, @source_digest, @path = method, source_digest, path
        @transaction_model, @transaction_input = transaction_model, transaction_input
        @source = source
        @backend = backend&.to_sym
      end

      def run
        termination_obligations = if @method[:mode] == 'total' && @backend != :smt
                                    Termination.new(@method, @source_digest).run
                                  elsif @method[:mode] == 'total'
                                    [{ id: "#{@method[:target]}:termination", claim: 'method terminates for every admitted input',
                                       status: 'UNKNOWN', scope: 'ir', requested_scope: 'ir', backend: 'none',
                                       assurance: 'unknown', basis: nil, axioms: [], assumptions: [],
                                       trusted_components: [], dependency_ids: [], source_digest: @source_digest,
                                       spec_digest: nil, artifact_digest: nil, evidence: nil, counterexample: nil,
                                       reason_codes: ['BACKEND_NOT_RUN'] }]
                                  else
                                    []
                                  end
        @termination_obligations = termination_obligations
        @transaction_obligations = TransactionContract.new(@method, @source_digest).run(
          database_model: @transaction_model, input: @transaction_input
        )
        params = @method[:params].map { |p| p[:name] }
        if @method[:body].to_s.strip.match?(/\A(?:raise|fail)\b/)
          return error_result('NO_RAISE_VIOLATION', 'no_raise method has an explicit exception exit') if @method[:clauses].any? { |c| c[:kind] == 'no_raise' }
          if @method[:clauses].any? { |c| c[:kind] == 'fails' } && @method[:clauses].none? { |c| c[:kind] == 'ensures' }
            exception_obligations = check_exception_exit(params)
            exception_errors = exception_obligations.flat_map do |obligation|
              obligation[:reason_codes].to_a.select { |code| %w[EXCEPTION_UNSUPPORTED UNDECLARED_EXCEPTION MISSING_EXCEPTION_POST].include?(code) }.map do |code|
                { code: code, message: obligation[:claim], line: @method[:body_line], column: 0 }
              end
            end
            return with_yield_obligation({ obligations: termination_obligations + exception_obligations + @transaction_obligations, errors: exception_errors })
          end
          return error_result('NO_NORMAL_EXIT', 'Normal postconditions cannot be proved when every path raises')
        end
        if @method[:clauses].any? { |clause| clause[:kind] == 'no_raise' } &&
           @method[:clauses].none? { |clause| clause[:kind] == 'ensures' }
          return with_yield_obligation({ obligations: termination_obligations + [check_no_raise] + @transaction_obligations,
            errors: [] })
        end
        types = @method[:types] || {}
        nullable_guards = nullable_guard_names
        return_sort = kernel_sort(@method[:return_type], types)
        return unknown_result('TYPE_BACKEND_UNSUPPORTED', "The verification backend does not model #{@method[:return_type]} values") unless return_sort
        unsupported_parameter = @method[:params].find do |parameter|
          kernel_sort(parameter[:type], types, nullable: nullable_guards.include?(parameter[:name])).nil?
        end
        if unsupported_parameter
          if unsupported_parameter[:type].to_s.end_with?('?') && !nullable_guards.include?(unsupported_parameter[:name])
            return unknown_result('NULLABLE_NOT_NARROWED', "Nullable parameter #{unsupported_parameter[:name]} reaches the verification backend without a non-nil precondition")
          end
          return unknown_result('TYPE_BACKEND_UNSUPPORTED', "The verification backend does not model #{unsupported_parameter[:type]} parameter values")
        end
        pre_texts = @method[:clauses].select { |c| c[:kind] == 'requires' }.map { |c| expand_specfuns(c[:text]) }.reject { |text| nullable_guard_text?(text) }
        @method[:params].each { |p| pre_texts.concat(Analysis::Types.refinement_constraints(p[:type], p[:name], types)) }
        declared_posts = @method[:clauses].select { |c| c[:kind] == 'ensures' }.map { |c| expand_specfuns(c[:text]) }
        source_flow = source_control_flow
        body_text = supported_conditional_body(@method[:body]) || @method[:body]
        return_refinements = Analysis::Types.refinement_constraints(@method[:return_type], 'result', types)
        post_claims = declared_posts + return_refinements.map { |constraint| "return type refinement: #{constraint}" }
        post_texts = if source_flow
                       declared_posts + return_refinements
                     else
                       (declared_posts + return_refinements).map { |s| s.gsub(/\bresult\b/, "(#{body_text})") }
                     end
        state_origins = Array(@method[:state_postcondition_origins])
        post_vacuous = declared_posts.each_with_index.map do |text, index|
          origin = state_origins[index]
          if valid_state_post_origin?(origin, text)
            origin[:source_vacuous]
          else
            vacuous_postcondition?(text)
          end
        end + Array.new(return_refinements.length, false)
        if nullable_operation_in_source?(@method[:body], nullable_guards) || declared_posts.any? { |text| nullable_operation_in_source?(text, nullable_guards) }
          return unknown_result('NULLABLE_NOT_NARROWED', 'Nullable value reaches an arithmetic or ordering operation without a non-nil precondition')
        end
        if @method[:unsupported_body] && body_text == @method[:body] && !source_flow
          return unknown_result('UNSUPPORTED_BODY', 'Method body has multiple statements outside the supported expression subset')
        end
        if unmodeled_control_body?(@method[:body]) && !source_flow
          return unknown_result('UNSUPPORTED_BODY', 'Rescue and ensure control flow are outside the supported expression subset')
        end
        if body_text == @method[:body] && @method[:body].to_s.lines.any? { |line| line.strip.start_with?('if ') } && !source_flow
          return unknown_result('UNSUPPORTED_BODY', 'Conditional body shape is outside the supported single if/else subset')
        end
        pre = parse(pre_texts.empty? ? 'true' : pre_texts.map { |s| "(#{s})" }.join(' && '))
        posts = post_texts.map { |s| parse(s) }
        posts = posts.map { |post| FlowPost.new(post, source_flow) } if source_flow
        body_expression = source_flow || parse(body_text)
        parameter_types = @method[:params].to_h do |p|
          type = p[:type] == 'Integer?' && nullable_guards.include?(p[:name]) ? 'Integer' : p[:type]
          [p[:name], type == 'Bool' ? :boolean : type == 'Integer' ? :integer : type]
        end
        if posts.any? { |post| post.inferred_type(post.tree, parameter_types) == :nullable_unsafe }
          return unknown_result('NULLABLE_NOT_NARROWED', 'Nullable value reaches a contract arithmetic or ordering operation without a non-nil precondition')
        end
        inferred_body_type = if source_flow
                               source_flow.inferred_type(parameter_types)
                             else
                               body_expression.inferred_type(body_expression.tree, parameter_types)
                             end
        expected_ir_type = { 'Integer' => :integer, 'Bool' => :boolean }.fetch(@method[:return_type], @method[:return_type])
        compatible = inferred_body_type == expected_ir_type || Analysis::Types.compatible?(inferred_body_type.to_s, @method[:return_type], types)
        if @method[:return_type] == 'Integer' && inferred_body_type == :integer
          compatible = true
        elsif @method[:return_type] == 'Integer' && %w[boolean nil].include?(inferred_body_type.to_s)
          compatible = false
        end
        if !compatible
          code = if @method[:params].any? { |p| p[:type].to_s.end_with?('?') }
                   'NULLABLE_NOT_NARROWED'
                 elsif @method[:params].any? { |p| types[p[:type]]&.dig(:kind).to_s == 'newtype' } || types[@method[:return_type]]&.dig(:kind).to_s == 'newtype'
                   'TYPE_MISMATCH'
                 else
                   'RETURN_TYPE_MISMATCH'
                 end
          return unknown_result(code, "Body type #{inferred_body_type} is not compatible with return type #{@method[:return_type]}")
        end
        raise IR::ParseError, 'Contract or body expression uses unsupported syntax' unless pre && posts.all?

        declarations = @method[:params].map do |parameter|
          "(declare-const #{parameter[:name]} #{kernel_sort(parameter[:type], types, nullable: nullable_guards.include?(parameter[:name]))})"
        end.join("\n")
        smt = Z3.new
        domain = smt.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{pre.smt})")
        witness = find_witness(params, pre)
        if witness.nil?
          return error_result('CONTRADICTORY_PRECONDITION', 'No input satisfies the declared requires clauses') if domain[:status] == :unsat
          return unknown_result('WITNESS_NOT_FOUND', 'Could not replay a nonempty-domain witness')
        end
        return unknown_result('SMT_DOMAIN_CONTRADICTS_WITNESS', 'Z3 says the input domain is empty but the independent evaluator found a witness') if domain[:status] == :unsat
        return unknown_result('ENTRY_DOMAIN_UNKNOWN', domain[:detail]) unless domain[:status] == :sat
        exit_witness = source_exit_witness('normal', witness, body_expression.evaluate(witness))

        checked_posts = posts.each_with_index.map do |post, ix|
          checked = smt.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{pre.smt})\n(assert (not #{post.smt}))")
          # A concrete counterexample is accepted only after the local evaluator
          # replays both the requires predicate and the failing postcondition.
          candidate = find_counterexample(params, pre, post)
          [checked, candidate]
        end
        all_smt_valid = checked_posts.all? { |checked, candidate| checked[:status] == :unsat && candidate.nil? }
        explicit_proof = @method[:clauses].find { |clause| clause[:kind] == 'proof' }
        explicit_proof_error = nil
        if explicit_proof && @backend != :smt
          if posts.length != 1
            lean_src = nil
            explicit_proof_error = 'EXPLICIT_PROOF_MULTIPLE_POSTS_UNSUPPORTED'
          else
            lean_src, explicit_proof_error = explicit_proof_source(params, pre, posts.first, explicit_proof)
          end
          lean = lean_src ? Lean.new.check(lean_src) : { valid: false, output: explicit_proof_error, failure_kind: 'rejected' }
        else
          lean_src = all_smt_valid && @backend != :smt ? lean_source(params, pre, posts, witness) : nil
          lean = lean_src ? Lean.new.check(lean_src) : { valid: false, output: (@backend == :smt ? 'Lean was not requested' : 'Lean skipped: SMT did not establish all obligations') }
        end
        obligations = posts.each_with_index.map do |post, ix|
          checked, candidate = checked_posts[ix]
          status = if candidate && checked[:status] == :unsat
                     'UNKNOWN'
                   elsif candidate
                     'REFUTED'
                   elsif post_vacuous[ix]
                     'UNKNOWN'
                   elsif checked[:status] == :unsat && @backend == :smt
                     'SMT_VALID'
                   elsif explicit_proof && @backend != :smt && checked[:status] != :sat && lean[:valid]
                     'PROVED'
                   elsif checked[:status] == :unsat && lean[:valid]
                     @backend == :lean ? 'PROVED' : 'SMT_VALID'
                   else
                     'UNKNOWN'
                   end
          {
            id: "#{@method[:target]}:ensures:#{ix + 1}", claim: "requires -> #{post_claims[ix]}",
            status: status, scope: 'ir', requested_scope: 'ir', backend: @backend == :smt ? 'smt' : status == 'PROVED' || status == 'SMT_VALID' ? (@backend == :lean ? 'lean' : 'smt') : checked[:status] == :unsat ? 'lean' : 'z3',
            assurance: status == 'PROVED' ? 'kernel_checked' : status == 'SMT_VALID' ? (@backend == :smt ? 'solver_validated' : 'solver_validated_with_lean_model_proof') : status == 'REFUTED' ? 'independently_replayed_counterexample' : 'unknown',
            basis: %w[PROVED SMT_VALID].include?(status) ? 'relative_to_tcb' : nil, axioms: lean[:used_axioms] || [], assumptions: [], trusted_components: ['Prism', 'RubyVow integer IR'] + (@backend == :smt ? [] : ['Lean kernel']) + ['Z3', 'CRuby'],
            dependency_ids: [], source_digest: @source_digest,
            spec_digest: Digest::SHA256.hexdigest(pre_texts.join("\n") + post_texts.join("\n")),
            artifact_digest: lean_src && Digest::SHA256.hexdigest(lean_src), evidence: {
              lean_source: lean_src, lean_output: lean[:output], lean_valid: lean[:valid],
              used_axioms: lean[:used_axioms] || [], approved_axiom_types: lean[:approved_axiom_types] || {},
              z3: checked[:detail], witness: witness, entry_exit_witness: exit_witness
            }.merge(valid_state_post_origin?(state_origins[ix], declared_posts[ix]) ?
              { state_postcondition_origin: state_origins[ix] } : {}),
            counterexample: candidate, reason_codes: status == 'UNKNOWN' ?
              [candidate ? 'SOLVER_REPLAY_CONFLICT' : post_vacuous[ix] ? 'SPECIFICATION_VACUOUS' : explicit_proof_error || unresolved_reason(lean_src, lean, 'SOLVER_OR_PROOF_UNKNOWN')] : []
          }
        end
        no_raise = @method[:clauses].any? { |c| c[:kind] == 'no_raise' } ? check_no_raise : nil
        with_yield_obligation({ obligations: termination_obligations + obligations + (no_raise ? [no_raise] : []) + @transaction_obligations, errors: [] })
      rescue IR::ParseError => e
        result = unknown_result('UNSUPPORTED_EXPRESSION', e.message)
        result[:obligations] << check_no_raise if @method[:clauses].any? { |c| c[:kind] == 'no_raise' }
        result
      end

      # Checks the call precondition independently of the implementation body.
      # TESTED means this concrete input satisfied the parsed integer-domain
      # obligation; it is not a proof about all calls or source coverage.
      def check_call(arguments)
        id = "#{@method[:target]}:call_precondition"
        unless arguments.is_a?(Hash)
          return call_result(id, "UNKNOWN", "call arguments must be a Hash", nil)
        end
        params = @method[:params]
        names = params.map { |param| param[:name] }
        supplied = arguments.to_h { |key, value| [key.to_s, value] }
        unless supplied.keys.sort == names.sort
          return call_result(id, "REFUTED", "call arguments do not match required parameter names", supplied)
        end
        unless params.all? { |param| param[:type] == "Integer" && supplied[param[:name]].is_a?(Integer) }
          return call_result(id, "REFUTED", "call arguments violate the declared Integer parameter types", supplied)
        end
        requires = @method[:clauses].select { |clause| clause[:kind] == "requires" }.map { |clause| clause[:text] }
        expression = parse(requires.empty? ? "true" : requires.map { |text| "(#{text})" }.join(" && "))
        passed = expression.evaluate(supplied) == true
        call_result(id, passed ? "TESTED" : "REFUTED",
                    passed ? "concrete call satisfies requires" : "concrete call violates requires", supplied)
      rescue IR::ParseError, KeyError, TypeError => error
        call_result(id, "UNKNOWN", "call obligation could not be evaluated: #{error.message}", arguments)
      end

      alias call_obligation check_call

      private

      def check_exception_exit(params)
        match = @method[:body].to_s.strip.match(/\A(?:raise|fail)\s+([A-Z]\w*(?:::[A-Z]\w*)*)\s*\z/)
        return [error_obligation('EXCEPTION_UNSUPPORTED', 'Only a direct declared exception class raise is supported')] unless match
        exception = match[1]
        declared = @method[:clauses].select { |c| c[:kind] == 'fails' }.flat_map { |c| c[:text].split(',').map(&:strip) }
        return [error_obligation('UNDECLARED_EXCEPTION', "#{exception} is absent from fails")] unless declared.include?(exception)
        return [error_obligation('UNDECLARED_EXCEPTION', "Declared failures #{(declared - [exception]).join(', ')} are not raised by this body")] unless declared == [exception]
        clauses = @method[:clauses].select { |c| c[:kind] == 'ensures_on' && c[:exception] == exception }
        missing = declared.reject { |name| @method[:clauses].any? { |c| c[:kind] == 'ensures_on' && c[:exception] == name } }
        return [error_obligation('MISSING_EXCEPTION_POST', "Missing ensures_on for #{missing.join(', ')}")] unless missing.empty?

        types = @method[:types] || {}
        pre_texts = @method[:clauses].select { |c| c[:kind] == 'requires' }.map { |c| expand_specfuns(c[:text]) }
        @method[:params].each { |p| pre_texts.concat(Analysis::Types.refinement_constraints(p[:type], p[:name], types)) }
        post_texts = clauses.map { |c| expand_specfuns(c[:text].gsub(/\bold\(([a-z_]\w*)\)/, '\\1')) }
        return unknown_result('UNSUPPORTED_BODY', 'Method body has multiple statements outside the supported expression subset') if @method[:unsupported_body]
        pre = parse(pre_texts.empty? ? 'true' : pre_texts.map { |s| "(#{s})" }.join(' && '))
        posts = post_texts.map { |s| parse(s) }
        declarations = params.map { |p| "(declare-const #{p} Int)" }.join("\n")
        z3 = Z3.new
        domain = z3.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{pre.smt})")
        witness = find_witness(params, pre)
        return [error_obligation('CONTRADICTORY_PRECONDITION', 'No input satisfies the exception contract precondition')] if witness.nil? && domain[:status] == :unsat
        return [unknown_obligation('EXCEPTION_DOMAIN_UNKNOWN', domain[:detail])] unless witness
        return [unknown_obligation('EXCEPTION_DOMAIN_REPLAY_CONFLICT', 'Solver and concrete replay disagree about the exception entry domain')] unless domain[:status] == :sat
        exit_witness = source_exit_witness('declared_exception', witness, exception: exception)
        obligations = posts.each_with_index.map do |post, index|
          checked = z3.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{pre.smt})\n(assert (not #{post.smt}))")
          candidate = find_exception_counterexample(params, pre, post)
          lean_source = if @backend != :smt && checked[:status] == :unsat && candidate.nil?
                          lean_source(params, pre, posts, witness)
                        end
          lean = lean_source ? Lean.new.check(lean_source) : { valid: false, output: (@backend == :smt ? 'Lean was not requested' : 'Lean skipped because exception postcondition was not SMT-valid') }
          status = if candidate && checked[:status] == :unsat
                     'UNKNOWN'
                   elsif candidate
                     'REFUTED'
                   elsif checked[:status] == :unsat && @backend == :smt
                     'SMT_VALID'
                   elsif checked[:status] == :unsat && lean[:valid]
                     @backend == :lean ? 'PROVED' : 'SMT_VALID'
                   else
                     'UNKNOWN'
                   end
          { id: "#{@method[:target]}:ensures_on:#{exception}:#{index + 1}", claim: "on #{exception}: #{clauses[index][:text]}",
            status: status, scope: 'ir', requested_scope: 'ir', backend: @backend == :smt ? 'smt' : status == 'PROVED' || status == 'SMT_VALID' ? (@backend == :lean ? 'lean' : 'smt') : 'z3',
            assurance: status == 'PROVED' ? 'kernel_checked' : status == 'SMT_VALID' ? (@backend == :smt ? 'solver_validated' : 'solver_validated_with_lean_model_proof') : status == 'REFUTED' ? 'independently_replayed_counterexample' : 'unknown',
            basis: %w[PROVED SMT_VALID].include?(status) ? 'relative_to_tcb' : nil, axioms: lean[:used_axioms] || [], assumptions: [],
            trusted_components: ['Prism', 'RubyVow integer IR'] + (@backend == :smt ? [] : ['Lean kernel']) + ['Z3', 'CRuby'], dependency_ids: [],
            source_digest: @source_digest, spec_digest: Digest::SHA256.hexdigest(pre_texts.join("\n") + post_texts.join("\n")),
            artifact_digest: lean_source && Digest::SHA256.hexdigest(lean_source),
            evidence: { lean_source: lean_source, lean_output: lean[:output], lean_valid: lean[:valid], used_axioms: lean[:used_axioms] || [], approved_axiom_types: lean[:approved_axiom_types] || {}, z3: checked[:detail], witness: witness, entry_exit_witness: exit_witness },
            counterexample: candidate, reason_codes: status == 'UNKNOWN' ? [candidate ? 'SOLVER_REPLAY_CONFLICT' : unresolved_reason(lean_source, lean, 'EXCEPTION_POST_UNKNOWN')] : [] }
        end
        obligations
      rescue IR::ParseError => e
        [unknown_obligation('EXCEPTION_POST_UNSUPPORTED', e.message)]
      end

      def check_no_raise
        parser = Prism.parse(@method[:body].to_s)
        unless parser.success?
          body = @method[:body].to_s
          return { id: "#{@method[:target]}:no_raise", claim: 'no exception escapes the method', status: 'UNKNOWN',
            scope: 'source', requested_scope: 'source', backend: 'none', assurance: 'unknown', basis: nil,
            axioms: [], dependency_ids: [], assumptions: [], source_digest: @source_digest,
            spec_digest: Digest::SHA256.hexdigest("no_raise\n#{body}"), artifact_digest: nil,
            evidence: nil, counterexample: nil, reason_codes: ['NO_RAISE_UNSUPPORTED'] }
        end
        calls = []
        variables = @method[:params].map { |parameter| parameter[:name] }
        visit = lambda do |node|
          local_read = node.is_a?(Prism::CallNode) && node.receiver.nil? && node.arguments.nil? && variables.include?(node.name.to_s)
          if node.is_a?(Prism::CallNode) && !local_read && !%w[+ - * == != < <= > >= && || ! -@].include?(node.name.to_s)
            calls << node.name.to_s
          end
          node.child_nodes.compact.each { |child| visit.call(child) } if node.respond_to?(:child_nodes)
        end
        visit.call(parser.value)
        status = calls.empty? ? 'CONDITIONAL' : 'UNKNOWN'
        scope = calls.empty? ? 'primitive IR' : 'source'
        { id: "#{@method[:target]}:no_raise", claim: 'no exception escapes the method', status: status, scope: scope, requested_scope: scope,
          backend: 'lean', assurance: status == 'CONDITIONAL' ? 'finite_expression_tcb' : 'unknown',
          basis: nil, axioms: [], dependency_ids: [], source_digest: @source_digest,
          spec_digest: Digest::SHA256.hexdigest("no_raise\n#{@method[:body]}"), artifact_digest: nil,
          assumptions: status == 'CONDITIONAL' ? ['source lowers to the total primitive integer/Bool expression kernel'] : [],
          evidence: { body: @method[:body], calls: calls }, counterexample: nil,
          reason_codes: status == 'CONDITIONAL' ? ['NO_RAISE_TRANSLATION_TCB'] : ['NO_RAISE_CALL_UNPROVEN'] }
      end

      def source_exit_witness(kind, input, value = nil, exception: nil)
        body = @method[:body].to_s
        {
          status: 'TESTED', source_target: @method[:target], source_digest: @source_digest,
          source_body_digest: Digest::SHA256.hexdigest(body), input: input, exit: kind,
          value: value, exception: exception,
          basis: 'bounded concrete replay of the source-derived supported method body'
        }
      end

      def expand_specfuns(text, stack = [])
        functions = @method[:specfuns] || {}
        output = +''
        index = 0
        while index < text.length
          match = text[index..].match(/\A([a-z_]\w*[!?]?)\s*\(/)
          function = match && functions[match[1]]
          unless function
            output << text[index]
            index += 1
            next
          end
          name = match[1]
          raise IR::ParseError, "recursive specfun #{name}" if stack.include?(name)
          open = index + match[0].rindex('(')
          close = matching_paren(text, open)
          args = split_arguments(text[(open + 1)...close])
          raise IR::ParseError, "arity mismatch in specfun #{name}" unless args.length == function[:params].length
          body = function[:body].dup
          function[:params].zip(args).each { |param, arg| body.gsub!(/\b#{Regexp.escape(param)}\b/, "(#{arg})") }
          output << "(#{expand_specfuns(body, stack + [name])})"
          index = close + 1
        end
        output
      end

      def find_exception_counterexample(params, pre, post)
        each_env(params) do |env|
          next unless pre.evaluate(env) == true
          return env unless post.evaluate(env) == true
        end
        nil
      end

      def matching_paren(text, opening)
        depth = 0
        (opening...text.length).each do |i|
          depth += 1 if text[i] == '('
          depth -= 1 if text[i] == ')'
          return i if depth.zero?
        end
        raise IR::ParseError, 'unclosed specfun call'
      end

      def split_arguments(text)
        return [] if text.strip.empty?
        depth = 0
        start = 0
        args = []
        text.each_char.with_index do |char, i|
          depth += 1 if char == '('
          depth -= 1 if char == ')'
          if char == ',' && depth.zero?
            args << text[start...i].strip
            start = i + 1
          end
        end
        args << text[start..].strip
        args
      end

      def error_obligation(code, message)
        { id: "#{@method[:target]}:exception", claim: message, status: 'UNKNOWN', scope: 'ir', requested_scope: 'ir', backend: 'none', assurance: 'unknown', basis: nil, axioms: [], assumptions: [], trusted_components: [], dependency_ids: [], source_digest: @source_digest, spec_digest: nil, artifact_digest: nil, evidence: nil, counterexample: nil, reason_codes: [code] }
      end

      def unknown_obligation(code, message)
        obligation = error_obligation(code, message)
        obligation[:reason_codes] << 'SOLVER_REPLAY_CONFLICT' if %w[SMT_DOMAIN_CONTRADICTS_WITNESS EXCEPTION_DOMAIN_REPLAY_CONFLICT].include?(code)
        obligation
      end

      def call_result(id, status, message, arguments)
        { id: id, claim: "call satisfies declared preconditions", status: status,
          scope: "concrete call input", backend: "independent_ir_evaluator",
          assurance: "bounded", arguments: arguments, message: message }
      end

      def unknown_result(code, message)
        reason_codes = [code]
        reason_codes << 'SOLVER_REPLAY_CONFLICT' if %w[SMT_DOMAIN_CONTRADICTS_WITNESS EXCEPTION_DOMAIN_REPLAY_CONFLICT].include?(code)
        with_yield_obligation({ obligations: Array(@termination_obligations) + Array(@transaction_obligations) + [{ id: "#{@method[:target]}:verification", claim: 'all declared ensures hold', status: 'UNKNOWN', scope: 'ir', requested_scope: 'ir', backend: 'none', assurance: 'unknown', basis: nil, axioms: [], assumptions: [], trusted_components: [], dependency_ids: [], source_digest: @source_digest, spec_digest: nil, artifact_digest: nil, evidence: nil, counterexample: nil, reason_codes: reason_codes }], errors: [{ code: code, message: message, line: @method[:header_line], column: 0 }] })
      end

      def unresolved_reason(proof_source, proof_result, fallback)
        return fallback unless @backend == :lean && proof_source && !proof_result[:valid]
        return 'LEAN_BACKEND_UNAVAILABLE' if proof_result[:failure_kind] == 'unavailable' || proof_result[:output].to_s.match?(/Lean unavailable/i)
        'LEAN_PROOF_REJECTED'
      end

      def error_result(code, message)
        with_yield_obligation({ obligations: Array(@termination_obligations) + Array(@transaction_obligations) + [{ id: "#{@method[:target]}:verification", claim: 'verification input is well formed and non-vacuous', status: 'UNKNOWN', scope: 'ir', requested_scope: 'ir', backend: 'none', assurance: 'unknown', basis: nil, axioms: [], assumptions: [], trusted_components: [], dependency_ids: [], source_digest: @source_digest, spec_digest: nil, artifact_digest: nil, evidence: nil, counterexample: nil, reason_codes: [code] }], errors: [{ code: code, message: message, line: @method[:header_line], column: 0 }] })
      end

      def with_yield_obligation(result)
        clause = Array(@method[:clauses]).find { |item| item[:kind] == 'yields' }
        return result unless clause
        target = @method[:target].to_s
        report = if @source.is_a?(String)
                   Analysis::YieldCounts.analyze(@source, target: target, bound: clause[:text], contract: @method)
                 else
                   { 'status' => 'UNKNOWN', 'complete' => false, 'reasons' => ['YIELD_SOURCE_UNAVAILABLE'] }
                 end
        status = report['status'] == 'REFUTED' ? 'REFUTED' : 'UNKNOWN'
        result[:obligations] << {
          id: "#{target}:yields", claim: "normal yield count satisfies #{clause[:text]}", status: status,
          scope: 'source', requested_scope: 'source', backend: 'bounded_source_analysis',
          assurance: status == 'REFUTED' ? 'counterexample' : 'unknown', assumptions: [], evidence: report,
          counterexample: status == 'REFUTED' ? report : nil,
          reason_codes: status == 'REFUTED' ? [] : (Array(report['reasons']).empty? ? ['YIELD_COUNT_UNVERIFIED'] : report['reasons'])
        }
        result
      end

      def parse(text) = IR::Expression.new(text)

      def vacuous_postcondition?(text)
        tree = parse(text).tree
        tree[0] == :binary && %w[== <= >=].include?(tree[1]) && tree[2] == tree[3]
      rescue IR::ParseError
        false
      end

      def valid_state_post_origin?(origin, normalized_text)
        origin.is_a?(Hash) && [true, false].include?(origin[:source_vacuous]) &&
          origin[:source_text].is_a?(String) && !origin[:source_text].empty? &&
          origin[:source_line].is_a?(Integer) && origin[:source_line].positive? &&
          origin[:source_digest] == Digest::SHA256.hexdigest(origin[:source_text]) &&
          origin[:normalized_digest] == Digest::SHA256.hexdigest(normalized_text)
      end

      class FlowPost
        attr_reader :tree

        def initialize(expression, flow)
          @expression, @flow = expression, flow
          @tree = expression.tree
        end

        def evaluate(env)
          @expression.evaluate(env.merge('result' => @flow.evaluate(env)))
        end

        def inferred_type(_node = nil, environment = {})
          @expression.inferred_type(@expression.tree, environment.merge('result' => @flow.inferred_type(environment)))
        end

        def smt
          @expression.smt.gsub(/\bresult\b/, @flow.smt)
        end

        def lean
          @expression.lean.gsub(/\bresult\b/, "(#{@flow.lean})")
        end
      end

      def source_control_flow
        body = @method[:body].to_s
        return nil if @method[:unsupported_body] && !@method[:control_flow_supported]
        has_static_helper_call = begin
          parsed_body = Prism.parse(body)
          class_name = @method[:target].to_s.split(/[.#]/, 2).first
          found = false
          visit = lambda do |node|
            if node.is_a?(Prism::CallNode) && node.receiver.is_a?(Prism::ConstantReadNode) &&
               node.receiver.name.to_s == class_name
              found = true
            end
            node.child_nodes.compact.each { |child| visit.call(child) } if node.respond_to?(:child_nodes)
          end
          visit.call(parsed_body.value) if parsed_body.success?
          found
        end
        return nil unless has_static_helper_call || body.match?(/\breturn\b|\b(?:if|unless)\b|\A\s*begin\b/m)
        return nil unless @method[:params].any?
        method_name = @method[:target].to_s.split(/[.#]/).last
        return nil unless method_name&.match?(/\A[a-z_]\w*[!?=]?\z/)
        parameters = @method[:params].map { |parameter| parameter[:name] }
        synthetic_target = "RubyVowFlow.#{method_name}"
        synthetic = "class RubyVowFlow\n  def self.#{method_name}(#{parameters.join(', ')})\n#{body.lines.map { |line| "    #{line}" }.join}  end\nend\n"
        flow_source = if has_static_helper_call
                        candidate = @source.to_s
                        unless Prism.parse(candidate).success?
                          candidate = Build.erase(@path, candidate, File.basename(@path.to_s).sub(/\.rbv\z/, '.rb')).first
                        end
                        candidate
                      else
                        synthetic
                      end
        flow_target = has_static_helper_call ? @method[:target].to_s : synthetic_target
        flow = IR::RubyFlow.from_source(flow_source, flow_target)
        return nil unless flow.params == parameters
        flow
      rescue IR::ParseError, StandardError
        nil
      end

      def kernel_sort(type, declarations, nullable: false)
        text = type.to_s
        is_nullable = text.end_with?('?')
        return nil if is_nullable && !nullable
        current = text.delete_suffix('?')
        seen = []
        while (definition = declarations[current])
          return nil if seen.include?(current)
          seen << current
          current = definition[:base].to_s
        end
        return 'Int' if current == 'Integer'
        return 'Bool' if current == 'Bool'
        nil
      end

      # Support one straight-line if/else expression. Nested control flow,
      # additional statements, rescue, and ensure stay explicitly unsupported.
      def supported_conditional_body(body)
        lines = body.to_s.lines.map(&:strip).reject(&:empty?)
        return nil unless lines.length == 5 && lines.first.start_with?('if ') && lines[2] == 'else' && lines.last == 'end'
        condition = lines[0].delete_prefix('if ').strip
        yes = lines[1]
        no = lines[3]
        return nil if [condition, yes, no].any?(&:empty?)
        "if #{condition} then #{yes} else #{no} end"
      rescue StandardError
        nil
      end

      # A begin/rescue or begin/ensure is a single Prism statement, but it is
      # not an expression in the integer IR. Refuse it at the body boundary so
      # callers get the control-flow diagnosis instead of a parser fallback.
      def unmodeled_control_body?(body)
        parsed = Prism.parse(body.to_s)
        return false unless parsed.success?
        root = parsed.value
        statements = root.statements.body
        return false unless statements.length == 1
        node = statements.first
        node.is_a?(Prism::BeginNode) && (node.rescue_clause || node.ensure_clause)
      rescue StandardError
        false
      end

      def nullable_guard_names
        @method[:clauses].select { |clause| clause[:kind] == 'requires' }.filter_map do |clause|
          match = clause[:text].strip.match(/\A([a-z_]\w*)\s*!=\s*nil\z|\Anil\s*!=\s*([a-z_]\w*)\z/)
          match && (match[1] || match[2])
        end
      end

      def nullable_guard_text?(text)
        text.strip.match?(/\A(?:[a-z_]\w*\s*!=\s*nil|nil\s*!=\s*[a-z_]\w*)\z/)
      end

      def nullable_operation_in_source?(source, nullable_guards)
        nullable_names = @method[:params].select { |param| param[:type].to_s.end_with?('?') }.map { |param| param[:name] } - nullable_guards
        return false if nullable_names.empty?
        parsed = Prism.parse(source.to_s)
        return true unless parsed.success?
        unsafe_names = nullable_names.dup
        read_unsafe = lambda do |node|
          node && node.respond_to?(:child_nodes) &&
            (((node.is_a?(Prism::LocalVariableReadNode) || (node.is_a?(Prism::CallNode) && node.receiver.nil? && node.arguments.nil?)) && unsafe_names.include?(node.name.to_s)) ||
             node.child_nodes.compact.any? { |child| read_unsafe.call(child) })
        end
        unsafe_operation = false
        visit = lambda do |node|
          next unless node.respond_to?(:child_nodes)
          if node.is_a?(Prism::LocalVariableWriteNode) && read_unsafe.call(node.value)
            unsafe_names << node.name.to_s
          end
          if node.is_a?(Prism::CallNode) && %i[+ - * / < <= > >= -@].include?(node.name) &&
              (read_unsafe.call(node.receiver) || Array(node.arguments&.arguments).any? { |arg| read_unsafe.call(arg) })
            unsafe_operation = true
          end
          node.child_nodes.compact.each { |child| visit.call(child) }
        end
        visit.call(parsed.value)
        unsafe_operation
      rescue StandardError
        true
      end

      def find_witness(params, pre)
        each_env(params) { |env| return env if pre.evaluate(env) == true }
        nil
      end

      def find_counterexample(params, pre, post)
        body = source_control_flow || parse(@method[:body])
        each_env(params) do |env|
          next unless pre.evaluate(env) == true
          result = body.evaluate(env)
          return env.merge('result' => result) unless post.evaluate(env) == true
        end
        nil
      end

      def each_env(params, &block)
        types = @method[:params].to_h { |p| [p[:name], p[:type]] }
        domains = params.map { |name| types[name] == 'Bool' ? [false, true] : (-10..10).to_a }
        recurse = lambda do |ix, env|
          return yield(env) if ix == params.length
          domains[ix].each do |v|
            found = recurse.call(ix + 1, env.merge(params[ix] => v))
            return found if found
          end
          nil
        end
        recurse.call(0, {})
      end

      def explicit_proof_source(params, pre, post, clause)
        theorem = clause[:theorem].to_s
        return [nil, 'EXPLICIT_PROOF_DECLARATION_INVALID'] unless
          theorem.match?(/\A[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+\z/)
        proof_path = @path.to_s.sub(/\.(?:rbv|rbvs|rb)\z/, '.lean')
        return [nil, 'EXPLICIT_PROOF_SOURCE_MISSING'] unless File.file?(proof_path)
        proof_bytes = File.binread(proof_path)
        proof_text = proof_bytes.dup.force_encoding(Encoding::UTF_8)
        return [nil, 'EXPLICIT_PROOF_SOURCE_ENCODING_INVALID'] unless proof_text.valid_encoding?
        types = @method[:params].to_h { |parameter| [parameter[:name], parameter[:type]] }
        binders = params.map { |name| "(#{name} : #{types[name] == 'Bool' ? 'Bool' : 'Int'})" }
        pre_term = lean_integer_term(pre.lean, annotate_literals: true)
        post_term = lean_integer_term(post.lean, annotate_literals: true)
        binders << "(hpre : #{pre_term})"
        prefix = proof_text.end_with?("\n") ? proof_text : "#{proof_text}\n"
        application = (params + ['hpre']).join(' ')
        source = "#{prefix}\ntheorem rubyvow_explicit_binding #{binders.join(' ')} : #{post_term} := @_root_.#{theorem} #{application}\n"
        [source, nil]
      rescue SystemCallError
        [nil, 'EXPLICIT_PROOF_SOURCE_UNAVAILABLE']
      end

      def lean_source(params, pre, posts, witness)
        types = @method[:params].to_h { |p| [p[:name], p[:type]] }
        vars = params.map { |p| "(#{p} : #{types[p] == 'Bool' ? 'Bool' : 'Int'})" }.join(' ')
        out = ['import Std', 'set_option autoImplicit false']
        proof = params.select { |p| types[p] == 'Bool' }.map { |p| "cases #{p} <;> " }.join + 'simp_all <;> omega'
        pre_term = lean_integer_term(pre.lean, annotate_literals: true)
        posts.each_with_index do |post, i|
          post_term = lean_integer_term(post.lean, annotate_literals: true)
          out << "theorem rubyvow_post_#{i + 1} #{vars} (hpre : #{pre_term}) : #{post_term} := by #{proof}"
        end
        if params.empty?
          out << "theorem rubyvow_admissible : #{pre_term} := by #{proof}"
          return out.join("\n")
        end
        out << "theorem rubyvow_admissible : ∃ #{params.join(' ')} : Int, #{pre_term} := by"
        witnesses = params.map { |p| types[p] == 'Bool' ? (witness.fetch(p) ? 'true' : 'false') : witness.fetch(p).to_s }
        binders = params.map { |p| "(#{p} : #{types[p] == 'Bool' ? 'Bool' : 'Int'})" }.join(' ')
        out[-1] = "theorem rubyvow_admissible : ∃ #{binders}, #{pre_term} := by"
        out << "  exact ⟨#{witnesses.join(', ')}, by simp_all <;> omega⟩"
        out.join("\n")
      end

      def lean_integer_term(term, annotate_literals: true)
        return term unless annotate_literals
        term.gsub(/(?<![[:alnum:]_])\d+(?![[:alnum:]_])/) { |literal| "(#{literal} : Int)" }
      end
    end
  end
end
