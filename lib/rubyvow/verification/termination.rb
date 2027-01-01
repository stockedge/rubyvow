# frozen_string_literal: true

module RubyVow
  module Verification
    class Termination
      def initialize(method, source_digest)
        @method, @source_digest = method, source_digest
      end

      def run
        measure = @method[:clauses].find { |c| c[:kind] == 'decreases' }&.dig(:text)&.strip
        unless measure
          primitive = primitive_expression
          return [primitive_termination(primitive)] if primitive
          exception = direct_declared_exception
          return [declared_exception_termination(exception)] if exception
          calls = method_calls(@method[:body])
          code = if calls.any? { |name| %w[sleep wait join lock synchronize acquire].include?(name) }
                   'BLOCKING_PROGRESS_UNPROVEN'
                 elsif calls.any? { |name| name == @method[:name] }
                   'RECURSION_UNBOUNDED'
                 else
                   'TERMINATION_EVIDENCE_MISSING'
                 end
          return [unknown(code, 'A total method needs a finite primitive body or a checked decreasing recursion; calls and waits are not assumed to progress')]
        end
        unless @method[:params].any? { |p| p[:name] == measure && p[:type] == 'Integer' }
          return [unknown('MEASURE_NOT_INTEGER_PARAMETER', 'decreases must name an Integer parameter')]
        end
        n = Regexp.escape(measure)
        name = Regexp.escape(@method[:name])
        pattern = /\A\s*#{n}\s*>\s*0\s*\?\s*(?:self\.)?#{name}\s*\(\s*#{n}\s*(?:-\s*(\d+))?\s*\)\s*:\s*(-?\d+)\s*\z/
        match = @method[:body].match(pattern)
        return [unknown('RECURSION_UNSUPPORTED', 'Expected a direct recursive conditional with a positive-measure guard') ] unless match
        unless @method[:params].map { |parameter| parameter[:name] } == [measure]
          return [unknown('RECURSION_ARGUMENT_MISMATCH', 'The recognized recursive call is supported only when the measure is the method’s sole parameter')]
        end
        delta = match[1] ? Integer(match[1], 10) : 0
        pre_texts = @method[:clauses].select { |c| c[:kind] == 'requires' }.map { |c| c[:text] }
        pre = IR::Expression.new(pre_texts.empty? ? 'true' : pre_texts.map { |t| "(#{t})" }.join(' && '))
        guard = IR::Expression.new("#{measure} > 0")
        next_measure = IR::Expression.new(delta.zero? ? measure : "#{measure} - #{delta}")
        params = @method[:params].map { |p| p[:name] }
        return [unknown('ENUMERATION_LIMIT', 'Local witness replay is capped at four integer parameters') ] if params.length > 4
        decl = params.map { |p| "(declare-const #{p} Int)" }.join("\n")
        z3 = Z3.new
        domain = z3.check_unsat("(set-logic ALL)\n#{decl}\n(assert #{pre.smt})")
        domain_witness = find_witness(params, pre)
        if domain[:status] == :unsat
          return [solver_replay_conflict('Entry-domain witness conflicts with solver UNSAT', domain_witness)] if domain_witness
          return [unknown('CONTRADICTORY_PRECONDITION', 'No admissible input for the total method')]
        end
        return [unknown('DOMAIN_UNKNOWN', domain[:detail])] unless domain[:status] == :sat
        return [unknown('DOMAIN_WITNESS_NOT_FOUND', 'Could not replay an admissible input')] unless domain_witness

        recursive_domain = z3.check_unsat("(set-logic ALL)\n#{decl}\n(assert #{pre.smt})\n(assert #{guard.smt})")
        return [unknown('RECURSIVE_PATH_UNKNOWN', recursive_domain[:detail])] if recursive_domain[:status] == :unknown
        if recursive_domain[:status] == :unsat
          return [unknown('NO_RECURSIVE_PATH', 'The recognized recursive branch is unreachable; finite-body totality is outside this slice')]
        end
        recursive_witness = find_pair_witness(params, pre, guard)
        return [unknown('RECURSIVE_WITNESS_NOT_FOUND', 'Could not replay an input entering the recursive branch')] unless recursive_witness

        next_measure_text = delta.zero? ? measure : "#{measure} - #{delta}"
        callee_pre = IR::Expression.new(pre_texts.empty? ? 'true' : pre_texts.map { |t| "(#{t.gsub(/\b#{Regexp.escape(measure)}\b/, "(#{next_measure_text})")})" }.join(' && '))
        bad_callee = z3.check_unsat("(set-logic ALL)\n#{decl}\n(assert #{pre.smt})\n(assert #{guard.smt})\n(assert (not #{callee_pre.smt}))")
        callee_witness = find_bad_callee(params, pre, guard, callee_pre)
        if callee_witness
          return [solver_replay_conflict('Recursive-precondition counterexample conflicts with solver UNSAT', callee_witness)] if bad_callee[:status] == :unsat
          return [refuted('RECURSIVE_PRECONDITION_REFUTED', 'Recursive argument does not satisfy the callee precondition', callee_witness)]
        end
        return [unknown('CALLEE_PRECONDITION_UNKNOWN', bad_callee[:detail])] unless bad_callee[:status] == :unsat

        sat_bad = z3.check_unsat("(set-logic ALL)\n#{decl}\n(assert #{pre.smt})\n(assert #{guard.smt})\n(assert (or (< #{next_measure.smt} 0) (not (< #{next_measure.smt} #{measure}))))")
        bad = find_bad(params, pre, guard, next_measure, measure)
        return [solver_replay_conflict('Measure counterexample conflicts with solver UNSAT', bad)] if bad && sat_bad[:status] == :unsat
        status = bad ? 'REFUTED' : sat_bad[:status] == :unsat ? 'SMT_VALID' : 'UNKNOWN'
        lean_src = sat_bad[:status] == :unsat ? lean_measure(params, pre, guard, next_measure, measure, callee_pre, domain_witness) : nil
        lean = lean_src ? Lean.new.check(lean_src) : { valid: false, output: 'Lean skipped because Z3 did not prove measure obligations' }
        status = 'UNKNOWN' if status == 'SMT_VALID' && !lean[:valid]
        [{ id: "#{@method[:target]}:termination", claim: "#{measure} remains a natural number and strictly decreases at every recursive call",
           status: status, scope: 'ir', requested_scope: 'ir', backend: status == 'SMT_VALID' ? 'smt' : 'z3',
           assurance: status == 'SMT_VALID' ? 'solver_validated_with_lean_model_proof' : status == 'REFUTED' ? 'independently_replayed_counterexample' : 'unknown',
           basis: status == 'SMT_VALID' ? 'relative_to_tcb' : nil, axioms: ['Lean standard foundations (full dependency audit pending)'], assumptions: [],
           trusted_components: ['Prism', 'RubyVow integer IR', 'Lean kernel', 'Z3'], dependency_ids: [], source_digest: @source_digest,
           spec_digest: Digest::SHA256.hexdigest(pre_texts.join("\n") + measure + @method[:body]), artifact_digest: lean_src && Digest::SHA256.hexdigest(lean_src),
           evidence: { lean_source: lean_src, lean_output: lean[:output], lean_valid: lean[:valid], used_axioms: lean[:used_axioms] || [], approved_axiom_types: lean[:approved_axiom_types] || {}, z3: sat_bad[:detail] }, counterexample: bad,
           reason_codes: status == 'UNKNOWN' ? ['TERMINATION_UNKNOWN'] : [] }]
      rescue IR::ParseError => e
        [unknown('TERMINATION_UNSUPPORTED', e.message)]
      end

      private

      def direct_declared_exception
        match = @method[:body].to_s.strip.match(/\A(?:raise|fail)\s+([A-Z]\w*(?:::[A-Z]\w*)*)\z/)
        return nil unless match
        declared = @method[:clauses].select { |clause| clause[:kind] == 'fails' }
          .flat_map { |clause| clause[:text].split(',').map(&:strip) }
        match[1] if declared == [match[1]]
      end

      def declared_exception_termination(exception)
        {
          id: "#{@method[:target]}:termination",
          claim: "the method reaches its direct declared #{exception} exception exit in finite modeled steps",
          status: 'CONDITIONAL', scope: 'ir', requested_scope: 'source', backend: 'structural',
          assurance: 'finite_direct_exception_exit_with_source_lowering_boundary', basis: nil,
          axioms: [], assumptions: [
            'the source frontend preserves the direct raise as the modeled exception exit',
            'modeled exception construction is finite; arbitrary Ruby exception constructors are outside this IR proof'
          ],
          trusted_components: ['Prism', 'RubyVow source parser', 'RubyVow exception-exit model'],
          dependency_ids: [], source_digest: @source_digest,
          spec_digest: Digest::SHA256.hexdigest(@method[:clauses].select { |clause| clause[:kind] == 'fails' }.map { |clause| clause[:text] }.join + @method[:body].to_s),
          artifact_digest: nil,
          evidence: { source_target: @method[:target], exception: exception,
                      exit: 'declared_exception', body_digest: Digest::SHA256.hexdigest(@method[:body].to_s) },
          counterexample: nil, reason_codes: ['DIRECT_DECLARED_EXCEPTION_EXIT']
        }
      end

      # A call-free primitive expression is structurally total in Lean. This
      # proves termination of the exact encoded IR term, not source-to-IR
      # correspondence; that separate boundary remains an explicit assumption.
      def primitive_expression
        parsed = Prism.parse(@method[:body].to_s)
        return nil unless parsed.success?
        params = @method[:params].to_h { |parameter| [parameter[:name], parameter[:type]] }
        calls = []
        visit = lambda do |node|
          if node.is_a?(Prism::CallNode)
            name = node.name.to_s
            primitive = %w[+ - * == != < <= > >= && || ! -@].include?(name)
            local = node.receiver.nil? && node.arguments.nil? && params.key?(name)
            literal = node.receiver.nil? && node.arguments.nil? && %w[true false nil].include?(name)
            calls << name unless primitive || local || literal
          end
          node.child_nodes.compact.each { |child| visit.call(child) } if node.respond_to?(:child_nodes)
        end
        visit.call(parsed.value)
        return nil unless calls.empty?
        expression = IR::Expression.new(@method[:body].to_s)
        type = expression.inferred_type(expression.tree, params.transform_values do |value|
          { 'Integer' => :integer, 'Bool' => :boolean }.fetch(value, :unsupported)
        end)
        return nil unless %i[integer boolean].include?(type)
        [expression, type, calls]
      rescue IR::ParseError
        nil
      end

      def primitive_termination(primitive)
        expression, type, calls = primitive
        params = @method[:params]
        return unknown('PRIMITIVE_TERMINATION_UNSUPPORTED_TYPE', 'Finite termination proof supports only Integer and Bool parameters') unless
          params.all? { |parameter| %w[Integer Bool].include?(parameter[:type]) }
        lean_type = type == :boolean ? 'Bool' : 'Int'
        lean_names = params.each_with_index.to_h { |parameter, index| [parameter[:name], "arg#{index}"] }
        lean_expression = expression.lean
        lean_names.sort_by { |name, _| -name.length }.each do |name, lean_name|
          lean_expression = lean_expression.gsub(/\b#{Regexp.escape(name)}\b/, lean_name)
        end
        arguments = params.each_with_index.map do |parameter, index|
          parameter_type = parameter[:type] == 'Bool' ? 'Bool' : 'Int'
          "(arg#{index} : #{parameter_type})"
        end.join(' ')
        names = params.each_index.map { |index| "arg#{index}" }
        applied = (['primitiveBody'] + names).join(' ')
        lean_source = [
          'import Std',
          'set_option autoImplicit false',
          "def primitiveBody #{arguments} : #{lean_type} := #{lean_expression}",
          "theorem primitive_termination #{arguments} : ∃ result : #{lean_type}, primitiveBody#{names.empty? ? '' : " #{names.join(' ')}"} = result := by",
          "  exact ⟨#{applied}, rfl⟩"
        ].join("\n")
        lean = Lean.new.check(lean_source)
        pre_texts = @method[:clauses].select { |clause| clause[:kind] == 'requires' }.map { |clause| clause[:text] }
        pre = IR::Expression.new(pre_texts.empty? ? 'true' : pre_texts.map { |text| "(#{text})" }.join(' && '))
        declarations = params.map do |parameter|
          "(declare-const #{parameter[:name]} #{parameter[:type] == 'Bool' ? 'Bool' : 'Int'})"
        end.join("\n")
        domain = Z3.new.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{pre.smt})")
        return unknown('CONTRADICTORY_PRECONDITION', 'No admissible input for the total method') if domain[:status] == :unsat
        return unknown('PRIMITIVE_DOMAIN_UNKNOWN', domain[:detail]) unless domain[:status] == :sat
        witness = find_primitive_witness(params, pre)
        return unknown('PRIMITIVE_DOMAIN_WITNESS_MISSING', 'No bounded concrete entry witness could be replayed') unless witness
        result = expression.evaluate(witness)
        return unknown('PRIMITIVE_LEAN_TERMINATION_FAILED', lean[:output]) unless lean[:valid]
        {
          id: "#{@method[:target]}:termination", claim: 'the call-free primitive IR expression terminates for every admitted input',
          status: 'CONDITIONAL', scope: 'ir', requested_scope: 'source', backend: 'lean',
          assurance: 'kernel_checked_ir_totality_with_source_lowering_boundary', basis: nil,
          axioms: lean[:used_axioms] || [],
          assumptions: ['Prism and the RubyVow frontend lower the exact method body to this call-free primitive expression'],
          trusted_components: ['Prism', 'RubyVow source parser', 'RubyVow integer/Bool IR', 'Lean kernel'],
          dependency_ids: [], source_digest: @source_digest,
          spec_digest: Digest::SHA256.hexdigest(pre_texts.join("\n") + @method[:body].to_s),
          artifact_digest: Digest::SHA256.hexdigest(lean_source),
          evidence: {
            source_target: @method[:target], source_body_digest: Digest::SHA256.hexdigest(@method[:body].to_s),
            source_method_digest: @source_digest, parameter_types: params.map { |parameter| [parameter[:name], parameter[:type]] },
            encoded_expression: expression.tree, forbidden_calls: calls, lean_source: lean_source,
            lean_output: lean[:output], lean_valid: lean[:valid], used_axioms: lean[:used_axioms] || [],
            domain_check: domain[:detail], lean_parameter_names: lean_names,
            entry_exit_witness: { status: 'TESTED', input: witness, exit: 'normal', value: result,
                                  body_digest: Digest::SHA256.hexdigest(@method[:body].to_s) }
          },
          counterexample: nil, reason_codes: ['SOURCE_LOWERING_BOUNDARY']
        }
      rescue IR::ParseError => error
        unknown('PRIMITIVE_TERMINATION_UNSUPPORTED', error.message)
      end

      def find_primitive_witness(params, pre)
        domains = params.map do |parameter|
          values = parameter[:type] == 'Bool' ? [false, true] : (-10..10).to_a
          [parameter[:name], values]
        end
        search = lambda do |index, environment|
          if index == domains.length
            return environment if pre.evaluate(environment) == true
            return nil
          end
          name, values = domains[index]
          values.each do |value|
            found = search.call(index + 1, environment.merge(name => value))
            return found if found
          end
          nil
        end
        search.call(0, {})
      end

      def method_calls(source)
        parsed = Prism.parse(source.to_s)
        return ['<parse-error>'] unless parsed.success?
        names = []
        visit = lambda do |node|
          if node.is_a?(Prism::CallNode)
            operator = %w[+ - * == != < <= > >= && || ! -@].include?(node.name.to_s)
            names << node.name.to_s unless operator
          end
          node.child_nodes.compact.each { |child| visit.call(child) } if node.respond_to?(:child_nodes)
        end
        visit.call(parsed.value)
        names
      end

      def find_bad(params, pre, guard, next_measure, measure)
        recurse = lambda do |index, env|
          if index == params.length
            return env.merge('next_measure' => next_measure.evaluate(env)) if pre.evaluate(env) == true && guard.evaluate(env) == true && (next_measure.evaluate(env) < 0 || next_measure.evaluate(env) >= env.fetch(measure))
            return nil
          end
          (-10..10).each do |value|
            result = recurse.call(index + 1, env.merge(params[index] => value))
            return result if result
          end
          nil
        end
        recurse.call(0, {})
      end

      def find_witness(params, pre)
        each_env(params) { |env| return env if pre.evaluate(env) == true }
        nil
      end

      def find_pair_witness(params, pre, guard)
        each_env(params) { |env| return env if pre.evaluate(env) == true && guard.evaluate(env) == true }
        nil
      end

      def find_bad_callee(params, pre, guard, callee_pre)
        each_env(params) do |env|
          next unless pre.evaluate(env) == true && guard.evaluate(env) == true
          measure = @method[:clauses].find { |c| c[:kind] == 'decreases' }[:text].strip
          delta = (@method[:body].match(/#{Regexp.escape(measure)}\s*-\s*(\d+)/)&.[](1) || '0').to_i
          next_value = env.fetch(measure) - delta
          return env.merge('callee_measure' => next_value) unless callee_pre.evaluate(env) == true
        end
        nil
      end

      def each_env(params)
        values = (-10..10).to_a
        recurse = lambda do |i, env|
          return yield(env) if i == params.length
          values.each do |v|
            found = recurse.call(i + 1, env.merge(params[i] => v))
            return found if found
          end
          nil
        end
        recurse.call(0, {})
      end

      def lean_measure(params, pre, guard, next_measure, measure, callee_pre, witness)
        vars = params.map { |p| "(#{p} : Int)" }.join(' ')
        [
          'import Std', 'set_option autoImplicit false',
          "theorem rubyvow_measure #{vars} (hpre : #{pre.lean}) (hguard : #{guard.lean}) : 0 ≤ #{next_measure.lean} ∧ #{next_measure.lean} < #{measure} := by omega",
          "theorem rubyvow_callee_pre #{vars} (hpre : #{pre.lean}) (hguard : #{guard.lean}) : #{callee_pre.lean} := by omega",
          "theorem rubyvow_admissible : ∃ #{params.join(' ')} : Int, #{pre.lean} := by exact ⟨#{params.map { |p| witness.fetch(p) }.join(', ')}, by omega⟩"
        ].join("\n")
      end

      def unknown(code, message)
        { id: "#{@method[:target]}:termination", claim: 'recursive measure decreases and is bounded below', status: 'UNKNOWN', scope: 'ir', requested_scope: 'ir', backend: 'none', assurance: 'unknown', basis: nil, axioms: [], assumptions: [], trusted_components: [], dependency_ids: [], source_digest: @source_digest, spec_digest: nil, artifact_digest: nil, evidence: nil, counterexample: nil, reason_codes: [code], message: message }
      end

      def refuted(code, message, counterexample)
        { id: "#{@method[:target]}:termination", claim: 'recursive call satisfies its precondition and strict decreasing measure', status: 'REFUTED', scope: 'ir', requested_scope: 'ir', backend: 'z3', assurance: 'independently_replayed_counterexample', basis: nil, axioms: [], assumptions: [], trusted_components: ['Prism', 'RubyVow integer IR', 'Z3'], dependency_ids: [], source_digest: @source_digest, spec_digest: nil, artifact_digest: nil, evidence: nil, counterexample: counterexample, reason_codes: [code], message: message }
      end

      def solver_replay_conflict(message, counterexample)
        { id: "#{@method[:target]}:termination", claim: 'solver and concrete termination evidence agree',
          status: 'UNKNOWN', scope: 'ir', requested_scope: 'ir', backend: 'z3_plus_independent_replay',
          assurance: 'conflicting_evidence_quarantined', basis: nil, axioms: [], assumptions: [],
          trusted_components: ['Prism', 'RubyVow integer IR', 'Z3', 'concrete replay'], dependency_ids: [],
          source_digest: @source_digest, spec_digest: nil, artifact_digest: nil, evidence: nil,
          counterexample: counterexample, reason_codes: ['SOLVER_REPLAY_CONFLICT'], message: message }
      end
    end
  end
end
