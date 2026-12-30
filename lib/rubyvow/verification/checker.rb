# frozen_string_literal: true

module RubyVow
  module Verification
    class Checker
      def initialize(method, source_digest, path)
        @method, @source_digest, @path = method, source_digest, path
      end

      def run
        termination_obligations = @method[:mode] == 'total' ? Termination.new(@method, @source_digest).run : []
        params = @method[:params].map { |p| p[:name] }
        if @method[:body].to_s.strip.match?(/\A(?:raise|fail)\b/)
          return error_result('NO_NORMAL_EXIT', 'Normal postconditions cannot be proved when every path raises')
        end
        pre_texts = @method[:clauses].select { |c| c[:kind] == 'requires' }.map { |c| c[:text] }
        post_texts = @method[:clauses].select { |c| c[:kind] == 'ensures' }.map { |c| c[:text].gsub(/\bresult\b/, "(#{@method[:body]})") }
        pre = parse(pre_texts.empty? ? 'true' : pre_texts.map { |s| "(#{s})" }.join(' && '))
        posts = post_texts.map { |s| parse(s) }
        body_expression = parse(@method[:body])
        parameter_types = @method[:params].to_h { |p| [p[:name], p[:type] == 'Integer' ? :integer : :unknown] }
        inferred_body_type = body_expression.inferred_type(body_expression.tree, parameter_types)
        if @method[:return_type] == 'Integer' && inferred_body_type != :integer
          return unknown_result('RETURN_TYPE_MISMATCH', "Integer method body inferred as #{inferred_body_type}")
        end
        raise IR::ParseError, 'Contract or body expression uses unsupported syntax' unless pre && posts.all?

        declarations = params.map { |p| "(declare-const #{p} Int)" }.join("\n")
        smt = Z3.new
        domain = smt.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{pre.smt})")
        witness = find_witness(params, pre)
        if witness.nil?
          return error_result('CONTRADICTORY_PRECONDITION', 'No input satisfies the declared requires clauses') if domain[:status] == :unsat
          return unknown_result('WITNESS_NOT_FOUND', 'Could not replay a nonempty-domain witness')
        end
        return unknown_result('SMT_DOMAIN_CONTRADICTS_WITNESS', 'Z3 says the input domain is empty but the independent evaluator found a witness') if domain[:status] == :unsat

        checked_posts = posts.each_with_index.map do |post, ix|
          checked = smt.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{pre.smt})\n(assert (not #{post.smt}))")
          # A concrete counterexample is accepted only after the local evaluator
          # replays both the requires predicate and the failing postcondition.
          candidate = find_counterexample(params, pre, post)
          [checked, candidate]
        end
        lean_src = checked_posts.all? { |checked, candidate| checked[:status] == :unsat && candidate.nil? } ? lean_source(params, pre, posts, witness) : nil
        lean = lean_src ? Lean.new.check(lean_src) : { valid: false, output: 'Lean skipped: SMT did not establish all obligations' }
        obligations = posts.each_with_index.map do |post, ix|
          checked, candidate = checked_posts[ix]
          status = candidate ? 'REFUTED' : checked[:status] == :unsat && lean[:valid] ? 'SMT_VALID' : 'UNKNOWN'
          {
            id: "#{@method[:target]}:ensures:#{ix + 1}", claim: "requires -> #{@method[:clauses].select { |c| c[:kind] == 'ensures' }[ix][:text]}",
            status: status, scope: 'ir', requested_scope: 'ir', backend: status == 'SMT_VALID' ? 'smt' : checked[:status] == :unsat ? 'lean' : 'z3',
            assurance: status == 'SMT_VALID' ? 'solver_validated_with_lean_model_proof' : status == 'REFUTED' ? 'independently_replayed_counterexample' : 'unknown',
            basis: status == 'SMT_VALID' ? 'relative_to_tcb' : nil, axioms: ['Lean standard foundations (full dependency audit pending)'], assumptions: [], trusted_components: ['Prism', 'RubyVow integer IR', 'Lean kernel', 'Z3', 'CRuby'],
            dependency_ids: [], source_digest: @source_digest,
            spec_digest: Digest::SHA256.hexdigest(pre_texts.join("\n") + post_texts.join("\n")),
            artifact_digest: lean_src && Digest::SHA256.hexdigest(lean_src), evidence: { lean_source: lean_src, lean_output: lean[:output], lean_valid: lean[:valid], z3: checked[:detail], witness: witness },
            counterexample: candidate, reason_codes: status == 'UNKNOWN' ? ['SOLVER_OR_PROOF_UNKNOWN'] : []
          }
        end
        { obligations: termination_obligations + obligations, errors: [] }
      rescue IR::ParseError => e
        result = unknown_result('UNSUPPORTED_EXPRESSION', e.message)
        result[:obligations] = (termination_obligations || []) + result[:obligations]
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

      def call_result(id, status, message, arguments)
        { id: id, claim: "call satisfies declared preconditions", status: status,
          scope: "concrete call input", backend: "independent_ir_evaluator",
          assurance: "bounded", arguments: arguments, message: message }
      end

      def unknown_result(code, message)
        { obligations: [{ id: "#{@method[:target]}:verification", claim: 'all declared ensures hold', status: 'UNKNOWN', scope: 'ir', requested_scope: 'ir', backend: 'none', assurance: 'unknown', basis: nil, axioms: [], assumptions: [], trusted_components: [], dependency_ids: [], source_digest: @source_digest, spec_digest: nil, artifact_digest: nil, evidence: nil, counterexample: nil, reason_codes: [code] }], errors: [{ code: code, message: message, line: @method[:header_line], column: 0 }] }
      end

      def error_result(code, message)
        { obligations: [{ id: "#{@method[:target]}:verification", claim: 'verification input is well formed and non-vacuous', status: 'UNKNOWN', scope: 'ir', requested_scope: 'ir', backend: 'none', assurance: 'unknown', basis: nil, axioms: [], assumptions: [], trusted_components: [], dependency_ids: [], source_digest: @source_digest, spec_digest: nil, artifact_digest: nil, evidence: nil, counterexample: nil, reason_codes: [code] }], errors: [{ code: code, message: message, line: @method[:header_line], column: 0 }] }
      end

      def parse(text) = IR::Expression.new(text)

      def find_witness(params, pre)
        each_env(params) { |env| return env if pre.evaluate(env) == true }
        nil
      end

      def find_counterexample(params, pre, post)
        body = parse(@method[:body])
        each_env(params) do |env|
          next unless pre.evaluate(env) == true
          result = body.evaluate(env)
          return env.merge('result' => result) unless post.evaluate(env) == true
        end
        nil
      end

      def each_env(params, &block)
        values = (-10..10).to_a
        recurse = lambda do |ix, env|
          return yield(env) if ix == params.length
          values.each do |v|
            found = recurse.call(ix + 1, env.merge(params[ix] => v))
            return found if found
          end
          nil
        end
        recurse.call(0, {})
      end

      def lean_source(params, pre, posts, witness)
        vars = params.map { |p| "(#{p} : Int)" }.join(' ')
        out = ['import Std', 'set_option autoImplicit false']
        posts.each_with_index { |post, i| out << "theorem rubyvow_post_#{i + 1} #{vars} (hpre : #{pre.lean}) : #{post.lean} := by omega" }
        out << "theorem rubyvow_admissible : ∃ #{params.join(' ')} : Int, #{pre.lean} := by"
        out << "  exact ⟨#{params.map { |p| witness.fetch(p) }.join(', ')}, by omega⟩"
        out.join("\n")
      end
    end
  end
end
