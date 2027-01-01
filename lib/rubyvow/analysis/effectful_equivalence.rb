# frozen_string_literal: true

require 'digest'

module RubyVow
  module Analysis
    # Restricted interpreter for T33 trace comparison. It records observable
    # calls, yields, scalar writes, explicit DB delta observations, return
    # values, and declared exception exits.
    # Source is parsed with Prism and never evaluated by Ruby.
    module EffectfulEquivalence
      Return = Class.new(StandardError) do
        attr_reader :value
        def initialize(value) = (@value = value)
      end
      Raised = Class.new(StandardError) do
        attr_reader :type
        def initialize(type) = (@type = type)
      end
      MissingObservation = Class.new(StandardError)
      NondeterministicLimit = Class.new(StandardError)
      MAX_RESPONSE_WORLDS = 256
      ExternalRef = Struct.new(:name)
      module_function

      def compare(left_source, right_source, target_a:, target_b:, inputs:)
        source_digests = { left: Digest::SHA256.hexdigest(left_source.to_s), right: Digest::SHA256.hexdigest(right_source.to_s) }
        left = method_for(left_source, target_a)
        right = method_for(right_source, target_b)
        raise ArgumentError, 'method parameters differ' unless left[:params] == right[:params]
        symbolic = symbolic_compare(left, right, target_a, target_b, inputs, source_digests)
        return symbolic.merge(source_digests: source_digests) if symbolic
        if inputs.empty?
          return { schema: 3, target: [target_a, target_b], source_digests: source_digests, status: 'UNKNOWN', scope: 'source', complete: false,
                   obligations: [{ id: "#{target_a}<=>#{target_b}:observable_trace", claim: 'return, exception, state writes, yield count, and ordered external calls agree',
                                  status: 'UNKNOWN', backend: 'independent_prism_trace_interpreter', assurance: 'not_executed',
                                  counterexample: nil, evidence: { compared_inputs: 0 }, assumptions: [], reason_codes: ['NO_REPLAY_INPUTS'] }],
                   reason_codes: ['NO_REPLAY_INPUTS'] }
        end
        worlds = inputs.flat_map { |input| response_worlds(input) }
        results = worlds.map do |input|
          { input: input, left: execute(left, input), right: execute(right, input) }
        end
        left_histories = unique_histories(results.map { |result| result[:left] })
        right_histories = unique_histories(results.map { |result| result[:right] })
        left_only = left_histories.reject { |history| right_histories.include?(history) }
        right_only = right_histories.reject { |history| left_histories.include?(history) }
        shared_world_mismatch = results.find { |result| result[:left] != result[:right] }
        counterexample = if left_only.empty? && right_only.empty? && shared_world_mismatch.nil?
                           nil
                         else
                           shared_world_mismatch&.merge(mismatch: true, shared_response_world_mismatch: true) ||
                             { input: worlds.first, left: left_only.first, right: right_only.first, mismatch: true,
                               left_only: left_only, right_only: right_only,
                               witness_source: 'finite response-world set comparison' }
                         end
        { schema: 3, target: [target_a, target_b], source_digests: source_digests, status: counterexample ? 'REFUTED' : 'TESTED',
          scope: 'finite input and external-response history sets', complete: false,
          obligations: [{ id: "#{target_a}<=>#{target_b}:observable_trace", claim: 'return, exception, state writes, yield count, and ordered external calls agree',
                         status: counterexample ? 'REFUTED' : 'TESTED', backend: 'independent_prism_trace_interpreter',
                         assurance: 'bounded_replay', counterexample: counterexample,
                         evidence: { compared_response_worlds: results.length, left_history_count: left_histories.length,
                                     right_history_count: right_histories.length, left_only: left_only, right_only: right_only,
                                     shared_response_worlds: results.length, observed: results,
                                     history_relation: 'both finite possible-history set inclusions and shared-response correlation checked' },
                         assumptions: ['finite supplied input set', 'finite supplied external-response alternatives shared between methods'], reason_codes: [] }],
          reason_codes: counterexample ? ['OBSERVABLE_TRACE_MISMATCH'] : [] }
      rescue MissingObservation => error
        { schema: 3, target: [target_a, target_b], source_digests: source_digests, status: 'UNKNOWN', scope: 'source', complete: false,
          obligations: [{ id: "#{target_a}<=>#{target_b}:observable_trace", claim: 'return, exception, state writes, yield count, and ordered external calls agree',
                         status: 'UNKNOWN', backend: 'independent_prism_trace_interpreter', assurance: 'unknown',
                         counterexample: nil, evidence: {}, assumptions: [], reason_codes: ['MISSING_EXTERNAL_OBSERVATION'] }],
          reason_codes: ['MISSING_EXTERNAL_OBSERVATION'], errors: [{ code: 'MISSING_EXTERNAL_OBSERVATION', message: error.message }] }
      rescue NondeterministicLimit => error
        { schema: 3, target: [target_a, target_b], source_digests: source_digests, status: 'UNKNOWN', scope: 'source', complete: false,
          obligations: [{ id: "#{target_a}<=>#{target_b}:observable_trace", claim: 'finite possible-history sets agree in both directions',
                         status: 'UNKNOWN', backend: 'independent_prism_trace_interpreter', assurance: 'bounded_model_limit',
                         counterexample: nil, evidence: {}, assumptions: [], reason_codes: ['NONDETERMINISTIC_TRACE_BOUND'] }],
          reason_codes: ['NONDETERMINISTIC_TRACE_BOUND'], errors: [{ code: 'NONDETERMINISTIC_TRACE_BOUND', message: error.message }] }
      rescue ArgumentError => error
        { schema: 3, target: [target_a, target_b], source_digests: source_digests, status: 'UNKNOWN', scope: 'source', complete: false,
          obligations: [], errors: [{ code: 'EFFECTFUL_EQUIV_UNSUPPORTED', message: error.message }], reason_codes: ['EFFECTFUL_EQUIV_UNSUPPORTED'] }
      rescue KeyError => error
        { schema: 3, target: [target_a, target_b], source_digests: source_digests, status: 'UNKNOWN', scope: 'source', complete: false,
          obligations: [{ id: "#{target_a}<=>#{target_b}:observable_trace", claim: 'return, exception, state writes, yield count, and ordered external calls agree',
                         status: 'UNKNOWN', backend: 'independent_prism_trace_interpreter', assurance: 'unknown',
                         counterexample: nil, evidence: {}, assumptions: [], reason_codes: ['MISSING_LOCAL_OR_STATE_OBSERVATION'] }],
          reason_codes: ['MISSING_LOCAL_OR_STATE_OBSERVATION'], errors: [{ code: 'MISSING_LOCAL_OR_STATE_OBSERVATION', message: error.message }] }
      end

      def symbolic_compare(left, right, target_a, target_b, replay_inputs, source_digests)
        # The symbolic trace model has no concrete database delta payload.
        # Preserve supplied DB observations in the concrete replay evidence.
        return nil if db_observations_supplied?(replay_inputs)
        # Finite response alternatives define a possible-history relation. Keep
        # the common response choices explicit instead of collapsing them into
        # a single path proof or replay witness.
        return nil if nondeterministic_responses?(replay_inputs)
        left_paths = trace_paths(left[:body])
        right_paths = trace_paths(right[:body])
        if (left_paths + right_paths).any? { |path| path[:events].any? { |event| event[:kind] == 'yield' } } && !yield_responses_supplied?(replay_inputs)
          return nil
        end
        declarations = left[:params].map { |name| "(declare-const #{name} Int)" }.join("\n")
        z3 = Verification::Z3.new
        pairs = []
        return nil unless path_family_complete?(left_paths, left[:params], declarations, z3)
        return nil unless path_family_complete?(right_paths, right[:params], declarations, z3)
        left_paths.each do |lp|
          right_paths.each do |rp|
            conditions = lp[:conditions] + rp[:conditions]
            pre = conditions.empty? ? 'true' : conditions.map { |condition| IR::Expression.new(condition).smt }.join(' ')
            overlap = z3.check_unsat("(set-logic ALL)\n#{declarations}\n(assert (and #{pre}))")
            next if overlap[:status] == :unsat
            return nil if overlap[:status] != :sat
            if [lp[:result], rp[:result]].include?('__shared_external_result__')
              return nil unless external_responses_supplied?(lp, rp, replay_inputs)
              # The observation relation below does not model arbitrary external
              # response values. Keep those outcomes in the independent replay path.
              return nil
            end
            equal = path_observations_equal?(lp, rp, conditions, declarations, z3)
            unless equal
              counterexample = replay_mismatch(left, right, lp, rp, conditions, replay_inputs)
              return nil unless counterexample
              obligation = { id: "#{target_a}<=>#{target_b}:observable_trace", claim: 'return, exception, state writes, yield count, and ordered external calls agree', status: 'REFUTED', backend: 'independent_prism_trace_interpreter', assurance: 'bounded_concrete_replay', counterexample: counterexample, reason_codes: ['OBSERVABLE_TRACE_MISMATCH'] }
              return { schema: 3, target: [target_a, target_b], status: 'REFUTED', scope: 'source-derived path trace', complete: false, obligations: [obligation], reason_codes: obligation[:reason_codes] }
            end
            pairs << [lp, rp, conditions]
          end
        end
        return nil if pairs.empty?
        lean_source = trace_equivalence_lean(left, right, left_paths, right_paths)
        return nil unless lean_source
        lean = Verification::Lean.new.check(lean_source)
        return nil unless lean[:valid]
        obligation = { id: "#{target_a}<=>#{target_b}:observable_trace", claim: 'for every integer input, both methods have the same return, exception, state, yield, and external call trace',
                       status: 'CONDITIONAL', backend: 'lean', assurance: 'kernel_checked_generated_trace_model', scope: 'translated source-derived symbolic path trace',
                       evidence: { lean_source: lean_source, lean_output: lean[:output], lean_valid: true, used_axioms: lean[:used_axioms] || [], path_pairs: pairs.length,
                                   left_path_count: left_paths.length, right_path_count: right_paths.length,
                                   source_digests: source_digests,
                                   history_relation: 'complete deterministic path partitions; source-derived observation lists proved equal for every input' },
                       assumptions: ['Prism trace extraction and pure path-condition lowering', 'external responses are shared between matching call sites'], counterexample: nil, reason_codes: ['TRACE_TRANSLATION_TCB'] }
        obligation[:reason_codes] = ['TRACE_TRANSLATION_TCB']
        { schema: 3, target: [target_a, target_b], status: 'CONDITIONAL', scope: 'translated source-derived symbolic path trace', complete: false, obligations: [obligation], reason_codes: obligation[:reason_codes] }
      rescue IR::ParseError, ArgumentError
        nil
      end

      def response_worlds(input)
        raw = input.to_h
        responses = raw[:responses] || raw['responses'] || {}
        raise MissingObservation, 'external response map must be a hash' unless responses.is_a?(Hash)
        choices = responses.filter_map do |key, response|
          next unless response.is_a?(Hash) && (response.key?('one_of') || response.key?(:one_of))
          alternatives = response['one_of'] || response[:one_of]
          raise MissingObservation, "one_of response #{key} must contain a nonempty array" unless alternatives.is_a?(Array) && !alternatives.empty?
          [key, alternatives]
        end
        world_count = choices.reduce(1) { |count, (_key, alternatives)| count * alternatives.length }
        raise NondeterministicLimit, "response alternatives expand to #{world_count} worlds (limit #{MAX_RESPONSE_WORLDS})" if world_count > MAX_RESPONSE_WORLDS
        variants = [{}]
        choices.each do |key, alternatives|
          variants = variants.flat_map { |selected| alternatives.map { |alternative| selected.merge(key => alternative) } }
        end
        return [input] if choices.empty?
        variants.map do |selected|
          world_responses = responses.merge(selected)
          raw.reject { |key, _value| key.to_s == 'responses' }.merge('responses' => world_responses)
        end
      end

      def nondeterministic_responses?(inputs)
        inputs.any? do |input|
          responses = input[:responses] || input['responses'] || {}
          responses.is_a?(Hash) && responses.values.any? do |response|
            response.is_a?(Hash) && (response.key?('one_of') || response.key?(:one_of))
          end
        end
      end

      def db_observations_supplied?(inputs)
        inputs.any? do |input|
          responses = input[:responses] || input['responses'] || {}
          responses.is_a?(Hash) && responses.values.any? do |response|
            alternatives = response.is_a?(Hash) ? (response['one_of'] || response[:one_of]) : nil
            choices = alternatives.is_a?(Array) ? alternatives : [response]
            choices.any? do |choice|
              choice.is_a?(Hash) && (choice.key?('db_changes') || choice.key?(:db_changes))
            end
          end
        end
      end

      def unique_histories(histories)
        histories.uniq
      end

      def path_family_complete?(paths, params, declarations, z3)
        return false if paths.empty?
        formulas = paths.map { |path| path_condition_smt(path[:conditions]) }
        covered = z3.check_unsat("(set-logic ALL)\n#{declarations}\n(assert (not (or #{formulas.join(' ')})))")
        return false unless covered[:status] == :unsat
        paths.each_with_index do |path, index|
          ((index + 1)...paths.length).each do |other_index|
            overlap = z3.check_unsat("(set-logic ALL)\n#{declarations}\n(assert (and #{formulas[index]} #{formulas[other_index]}))")
            return false unless overlap[:status] == :unsat
          end
        end
        true
      rescue IR::ParseError
        false
      end

      def path_condition_smt(conditions)
        return 'true' if conditions.empty?
        return IR::Expression.new(conditions.first).smt if conditions.length == 1
        "(and #{conditions.map { |condition| IR::Expression.new(condition).smt }.join(' ')})"
      end

      def trace_equivalence_lean(left, right, left_paths, right_paths)
        params = left[:params]
        return nil if (left_paths + right_paths).any? { |path| path[:result] == '__shared_external_result__' }
        return nil unless (left_paths + right_paths).all? { |path| supported_trace_path?(path, params) }

        param_binders = params.map { |name| "(#{name} : Int)" }.join(' ')
        args = params.join(' ')
        left_body = lean_path_dispatch(left_paths)
        right_body = lean_path_dispatch(right_paths)
        return nil unless left_body && right_body
        conditions = (left_paths + right_paths).flat_map { |path| path[:conditions] }.map { |condition| base_path_condition(condition) }.uniq
        return nil if conditions.length > 8
        theorem = if params.empty?
                    'theorem rubyvow_trace_equivalent : rubyvow_left = rubyvow_right := by simp [rubyvow_left, rubyvow_right]'
                  else
                    vars = params.map { |name| "(#{name} : Int)" }.join(' ')
                    tactics = lean_case_tactics(conditions, params)
                    return nil unless tactics
                    "theorem rubyvow_trace_equivalent : ∀ #{vars}, rubyvow_left #{args} = rubyvow_right #{args} := by\n  intro #{args}\n#{tactics}"
                  end
        partition_theorems = lean_partition_theorems('left', left_paths, params) +
          lean_partition_theorems('right', right_paths, params)
        (['import Std', 'set_option autoImplicit false',
          'inductive Observation where',
          '  | returned (value : Int)',
          '  | returnedNil',
          '  | raised (name : String)',
          '  | call (receiver : String) (name : String) (arguments : List Int)',
          '  | yielded (arguments : List Int)',
          '  | stateWrite (name : String) (value : Int)',
          'deriving DecidableEq',
          "def rubyvow_left #{param_binders} : List Observation := #{left_body}",
          "def rubyvow_right #{param_binders} : List Observation := #{right_body}",
          *partition_theorems,
          theorem]).join("\n")
      rescue IR::ParseError, ArgumentError
        nil
      end

      def supported_trace_path?(path, params)
        return false if path[:result] == '__shared_external_result__' || path[:result] == '__shared_yield_result__'
        environment = params.to_h { |name| [name, :integer] }
        path[:events].all? do |event|
          event[:args].all? do |argument|
            expression = IR::Expression.new(argument)
            expression.inferred_type(expression.tree, environment) == :integer
          end
        end && (path[:result].nil? || begin
          expression = IR::Expression.new(path[:result])
          expression.inferred_type(expression.tree, environment) == :integer
        end)
      rescue IR::ParseError
        false
      end

      def lean_path_dispatch(paths)
        fallback = '[]'
        paths.reverse_each do |path|
          observation = lean_path_observation(path)
          condition = path[:conditions].empty? ? 'True' : path[:conditions].map { |item| IR::Expression.new(item).lean }.join(' ∧ ')
          fallback = "if #{condition} then #{observation} else #{fallback}"
        end
        fallback
      end

      def lean_path_observation(path)
        observations = path[:events].map do |event|
          args = event[:args].map { |argument| IR::Expression.new(argument).lean }.join(', ')
          case event[:kind]
          when 'call' then ".call #{JSON.generate(event[:receiver])} #{JSON.generate(event[:name])} [#{args}]"
          when 'yield' then ".yielded [#{args}]"
          when 'state_write' then ".stateWrite #{JSON.generate(event[:name])} #{args}"
          else raise ArgumentError, 'unsupported observable event'
          end
        end
        if path[:exception]
          observations << ".raised #{JSON.generate(path[:exception])}"
        elsif path[:result].nil?
          observations << '.returnedNil'
        else
          observations << ".returned #{IR::Expression.new(path[:result]).lean}"
        end
        "[#{observations.join(', ')}]"
      end

      def base_path_condition(condition)
        text = condition.to_s.strip
        text.start_with?('!(') && text.end_with?(')') ? text[2...-1] : text
      end

      def lean_partition_theorems(side, paths, params)
        args = params.join(' ')
        binder = params.map { |name| "(#{name} : Int)" }.join(' ')
        quantifier = params.empty? ? '' : "∀ #{binder}, "
        conditions = paths.map { |path| lean_path_condition(path[:conditions]) }
        cover = conditions.join(' ∨ ')
        intro = if params.empty?
                  '  trivial'
                elsif cover == 'True'
                  "  intro #{args}\n  trivial"
                else
                  "  intro #{args}\n  omega"
                end
        theorems = ["theorem rubyvow_#{side}_paths_cover : #{quantifier}#{cover} := by\n#{intro}"]
        paths.each_with_index do |left, index|
          ((index + 1)...paths.length).each do |other_index|
            first = conditions[index]
            second = conditions[other_index]
            proof = params.empty? ? '  omega' : "  intro #{args}\n  omega"
            theorems << "theorem rubyvow_#{side}_paths_disjoint_#{index}_#{other_index} : #{quantifier}¬ (#{first} ∧ #{second}) := by\n#{proof}"
          end
        end
        theorems
      end

      def lean_path_condition(conditions)
        return 'True' if conditions.empty?
        conditions.map { |condition| IR::Expression.new(condition).lean }.join(' ∧ ')
      end

      def lean_case_tactics(conditions, params)
        return "  simp [rubyvow_left, rubyvow_right] <;> omega" if conditions.empty?
        build = lambda do |index, indent, hypotheses|
          if index == conditions.length
            "#{indent}simp [rubyvow_left, rubyvow_right, #{hypotheses.join(', ')}] <;> omega\n"
          else
            name = "h#{index}"
            condition = IR::Expression.new(conditions[index]).lean
            branch = lambda do |next_hypotheses|
              child = build.call(index + 1, "#{indent}  ", next_hypotheses)
              child_lines = child.lines
              "#{indent}· #{child_lines.first.lstrip}" + child_lines.drop(1).map { |line| "#{indent}  #{line}" }.join
            end
            "#{indent}by_cases #{name} : #{condition}\n" + branch.call(hypotheses + [name]) + branch.call(hypotheses + [name])
          end
        end
        build.call(0, '  ', [])
      end

      def trace_paths(body)
        initial = { conditions: [], events: [], result: nil, exception: nil, terminated: false }
        paths = walk_nodes(body.is_a?(Prism::StatementsNode) ? body.body : [body].compact, [initial])
        paths
      end

      def walk_nodes(nodes, paths)
        nodes.each do |node|
          next_paths = []
          paths.each do |path|
            if path[:terminated]
              next_paths << path
            elsif node.is_a?(Prism::IfNode)
              raise ArgumentError, 'elsif chains are outside symbolic trace subset' if node.subsequent.is_a?(Prism::IfNode)
              condition = node.predicate.location.slice
              yes = path.merge(conditions: path[:conditions] + [condition], events: path[:events].dup)
              no = path.merge(conditions: path[:conditions] + ["!(#{condition})"], events: path[:events].dup)
              next_paths.concat(walk_nodes(node.statements&.body || [], [yes]))
              alternative = node.subsequent.is_a?(Prism::ElseNode) ? node.subsequent.statements&.body : []
              next_paths.concat(walk_nodes(alternative || [], [no]))
            elsif node.is_a?(Prism::ReturnNode)
              args = node.arguments&.arguments || []
              next_paths << path.merge(result: args.length == 1 ? args.first.location.slice : nil, terminated: true)
            elsif node.is_a?(Prism::YieldNode)
              args = node.arguments&.arguments || []
              event = { kind: 'yield', receiver: nil, name: 'yield', args: args.map { |arg| arg.location.slice } }
              next_paths << path.merge(events: path[:events] + [event], result: '__shared_yield_result__')
            elsif node.is_a?(Prism::LocalVariableWriteNode)
              raise ArgumentError, 'local assignments are outside symbolic trace subset'
            elsif node.is_a?(Prism::CallNode) && %i[raise fail].include?(node.name)
              exception = exception_name((node.arguments&.arguments || []).first)
              next_paths << path.merge(exception: exception, terminated: true)
            elsif node.is_a?(Prism::CallNode) && node.receiver && !%w[+ - * == != < <= > >= && ||].include?(node.name.to_s)
              args = node.arguments&.arguments || []
              event = { kind: 'call', receiver: node.receiver.location.slice, name: node.name.to_s, args: args.map { |arg| arg.location.slice } }
              next_paths << path.merge(events: path[:events] + [event], result: '__shared_external_result__')
            elsif node.is_a?(Prism::InstanceVariableWriteNode)
              next_paths << path.merge(events: path[:events] + [{ kind: 'state_write', receiver: nil, name: node.name.to_s, args: [node.value.location.slice] }], result: node.value.location.slice)
            else
              begin
                IR::Expression.new(node.location.slice)
              rescue IR::ParseError
                raise ArgumentError, "unsupported symbolic trace node #{node.class}"
              end
              path[:result] = node.location.slice
              next_paths << path
            end
          end
          paths = next_paths
        end
        paths
      end

      def path_observations_equal?(left, right, conditions, declarations, z3)
        return false unless left[:exception] == right[:exception]
        return false unless left[:events].length == right[:events].length
        left[:events].zip(right[:events]).each do |a, b|
          return false unless [a[:kind], a[:receiver], a[:name], a[:args].length] == [b[:kind], b[:receiver], b[:name], b[:args].length]
          a[:args].zip(b[:args]).each do |l, r|
            next if l == r
            unequal = "(not (= #{IR::Expression.new(l).smt} #{IR::Expression.new(r).smt}))"
            pre = conditions.empty? ? 'true' : conditions.map { |condition| IR::Expression.new(condition).smt }.join(' ')
            return false unless z3.check_unsat("(set-logic ALL)\n#{declarations}\n(assert (and #{pre}))\n(assert #{unequal})")[:status] == :unsat
          end
        end
        return true if left[:result] == right[:result] && left[:result].nil?
        return false unless left[:result] && right[:result]
        return true if left[:result] == right[:result]
        pre = conditions.empty? ? 'true' : conditions.map { |condition| IR::Expression.new(condition).smt }.join(' ')
        unequal = "(not (= #{IR::Expression.new(left[:result]).smt} #{IR::Expression.new(right[:result]).smt}))"
        z3.check_unsat("(set-logic ALL)\n#{declarations}\n(assert (and #{pre}))\n(assert #{unequal})")[:status] == :unsat
      end

      def external_responses_supplied?(left, right, inputs)
        calls = (left[:events] + right[:events]).select { |event| event[:kind] == 'call' }
        return true if calls.empty?
        inputs.any? do |input|
          responses = input[:responses] || input['responses'] || {}
          calls.all? { |call| responses.key?("#{call[:receiver]}.#{call[:name]}") }
        end
      end

      def yield_responses_supplied?(inputs)
        !inputs.empty? && inputs.all? do |input|
          responses = input[:responses] || input['responses'] || {}
          responses.key?('yield') || responses.key?(:yield)
        end
      end

      # A satisfiable path pair with different traces is only a counterexample
      # after the independent Prism interpreter reproduces it. Prefer supplied
      # inputs, then search a bounded, constant-aware domain; if that cannot
      # replay the solver witness, the caller stays conservative.
      def replay_mismatch(left, right, left_path, right_path, conditions, supplied)
        candidates = supplied.filter_map do |input|
          next unless input.respond_to?(:to_h)
          values = input.to_h.transform_keys(&:to_s)
          method_values = values.reject { |key, _| key == 'responses' }
          values if method_values.keys.sort == left[:params].sort
        end
        constants = conditions.flat_map { |condition| condition.scan(/\b\d+\b/).map(&:to_i) }
        domain = ([-2, -1, 0, 1, 2] + constants.flat_map { |value| [value - 1, value, value + 1] }).uniq
        return nil if left[:params].length > 4 || domain.length**left[:params].length > 4096
        build = lambda do |index, env|
          if index == left[:params].length
            candidates << env unless candidates.include?(env)
            next
          end
          domain.each { |value| build.call(index + 1, env.merge(left[:params][index] => value)) }
        end
        build.call(0, {})
        candidates.each do |input|
          begin
            values = input.to_h.reject { |key, _| key.to_s == 'responses' }.transform_keys(&:to_s)
            next unless conditions.all? { |condition| IR::Expression.new(condition).evaluate(values) == true }
            ltrace = execute(left, input)
            rtrace = execute(right, input)
            next if ltrace == rtrace
            return { input: input, left: ltrace, right: rtrace, mismatch: true,
                     path_pair: { left: left_path[:conditions], right: right_path[:conditions] },
                     witness_source: 'independent Prism replay' }
          rescue ArgumentError, IR::ParseError, KeyError, TypeError, MissingObservation
            next
          end
        end
        nil
      end

      def method_for(source, target)
        parsed = Prism.parse(source)
        raise ArgumentError, "invalid Ruby source: #{parsed.errors.first.message}" unless parsed.success?
        name = target.to_s.split(/[.#]/).last
        found = []
        walk = lambda do |node|
          found << node if node.is_a?(Prism::DefNode) && node.name.to_s == name
          node.child_nodes.compact.each { |child| walk.call(child) } if node.respond_to?(:child_nodes)
        end
        walk.call(parsed.value)
        raise ArgumentError, "target not unique: #{target}" unless found.length == 1
        method = found.first
        params = method.parameters&.requireds&.map { |parameter| parameter.name.to_s } || []
        raise ArgumentError, 'only required positional parameters are supported' unless method.parameters&.optionals&.empty? && method.parameters.rest.nil? && method.parameters.keywords.empty? && method.parameters.block.nil?
        { name: name, params: params, body: method.body }
      end

      def execute(method, supplied)
        raw = supplied.to_h
        state = raw[:state] || raw['state'] || {}
        raise ArgumentError, 'initial state must be a hash' unless state.is_a?(Hash)
        env = raw.reject { |key, _value| %w[responses state].include?(key.to_s) }.transform_keys(&:to_s)
        raise ArgumentError, 'input keys do not match method parameters' unless env.keys.sort == method[:params].sort
        state = state.transform_keys(&:to_s)
        raise ArgumentError, 'state keys must be instance-variable names' unless state.keys.all? { |key| key.match?(/\A@[a-z_]\w*\z/) }
        env.merge!(state)
        events = []
        responses = supplied[:responses] || supplied['responses'] || {}
        result = begin
          value = execute_nodes(method[:body], env, events, responses, { yield_index: 0 })
          { value: value, exception: nil }
        rescue Return => returned
          { value: returned.value, exception: nil }
        rescue Raised => raised
          { value: nil, exception: raised.type }
        end
        raise MissingObservation, 'method result depends on an external call without a supplied response' if result[:value].is_a?(ExternalRef)
        final_state = env.select { |key, _value| key.start_with?('@') }
        { result: result, events: events, state: final_state }
      end

      def execute_nodes(node, env, events, responses, yield_state)
        nodes = node.is_a?(Prism::StatementsNode) ? node.body : [node].compact
        value = nil
        nodes.each do |statement|
          value = case statement
                  when Prism::LocalVariableWriteNode
                    env[statement.name.to_s] = evaluate(statement.value, env, events, responses, yield_state)
                  when Prism::IfNode
                    raise ArgumentError, 'elsif chains are outside trace replay subset' if statement.subsequent.is_a?(Prism::IfNode)
                    condition = evaluate(statement.predicate, env, events, responses, yield_state)
                    raise MissingObservation, 'external call result controls a branch but has no supplied response' if condition.is_a?(ExternalRef)
                    branch = condition ? statement.statements : statement.subsequent&.statements
                    execute_nodes(branch, env, events, responses, yield_state) if branch
                  when Prism::ReturnNode
                    args = statement.arguments&.arguments || []
                    raise ArgumentError, 'return requires one value' unless args.length == 1
                    raise Return, evaluate(args.first, env, events, responses, yield_state)
                  when Prism::YieldNode
                    arguments = statement.arguments&.arguments || []
                    values = arguments.map { |arg| evaluate(arg, env, events, responses, yield_state) }
                    events << ['yield', values]
                    consume_yield_reply(responses, yield_state, events)
                  else
                    evaluate(statement, env, events, responses, yield_state)
                  end
        end
        value
      end

      def consume_yield_reply(responses, state, events)
        replies = responses['yield'] || responses[:yield]
        raise MissingObservation, 'block response is required to observe yield exits' if replies.nil?
        reply = replies.is_a?(Array) ? replies[state[:yield_index]] : replies
        raise MissingObservation, 'yield response sequence is incomplete' if reply.nil?
        state[:yield_index] += 1
        reply = reply.transform_keys(&:to_s) if reply.is_a?(Hash)
        unless reply.is_a?(Hash) && reply.keys.one?
          raise MissingObservation, 'yield response must select one value, exception, or non-local return'
        end
        if reply.key?('value')
          reply['value']
        elsif reply.key?('exception') && reply['exception'].is_a?(String)
          raise Raised, reply['exception']
        elsif reply.key?('nonlocal_return')
          events << ['nonlocal_return', reply['nonlocal_return']]
          raise Return, reply['nonlocal_return']
        elsif reply.key?('nonlocal_break')
          events << ['nonlocal_break', reply['nonlocal_break']]
          raise Return, reply['nonlocal_break']
        else
          raise MissingObservation, 'unsupported yield response'
        end
      end

      def evaluate(node, env, events, responses, yield_state)
        case node
        when Prism::IntegerNode then node.value
        when Prism::StringNode then node.unescaped
        when Prism::TrueNode then true
        when Prism::FalseNode then false
        when Prism::NilNode then nil
        when Prism::LocalVariableReadNode then env.fetch(node.name.to_s)
        when Prism::IfNode then execute_nodes(node, env, events, responses, yield_state)
        when Prism::CallNode then evaluate_call(node, env, events, responses, yield_state)
        when Prism::InstanceVariableReadNode
          raise MissingObservation, "initial state missing #{node.name}" unless env.key?(node.name.to_s)
          env.fetch(node.name.to_s)
        when Prism::InstanceVariableWriteNode
          value = evaluate(node.value, env, events, responses, yield_state)
          env[node.name.to_s] = value
          events << ['state_write', node.name.to_s, value]
          value
        else raise ArgumentError, "unsupported K expression #{node.class}"
        end
      end

      def evaluate_call(node, env, events, responses, yield_state)
        name = node.name.to_s
        args = node.arguments&.arguments || []
        if node.receiver.nil?
          if %w[raise fail].include?(name)
            raise Raised, exception_name(args.first)
          end
          raise ArgumentError, "unsupported bare call #{name}"
        end
        receiver = if node.receiver.is_a?(Prism::CallNode) && node.receiver.receiver.nil? && node.receiver.arguments.nil? && !env.key?(node.receiver.name.to_s)
                     ExternalRef.new(node.receiver.name.to_s)
                   else
                     evaluate(node.receiver, env, events, responses, yield_state)
                   end
        values = args.map { |arg| evaluate(arg, env, events, responses, yield_state) }
        raise MissingObservation, 'external call argument depends on an unobserved response' if values.any? { |value| value.is_a?(ExternalRef) }
        if %w[+ - * == != < <= > >= && ||].include?(name)
          raise MissingObservation, 'external call result used by an operator without a supplied response' if receiver.is_a?(ExternalRef)
          return (receiver && values.first) if name == '&&'
          return (receiver || values.first) if name == '||'
          return receiver.public_send(name, values.first)
        end
        label = node.receiver.slice.to_s
        events << ['call', label, name, values]
        response_key = "#{label}.#{name}"
        response = responses.fetch(response_key) { responses.fetch(response_key.to_sym) { ExternalRef.new("unobserved:#{response_key}") } }
        if response.is_a?(Hash)
          response = response.transform_keys(&:to_s)
          # DB changes are supplied observations associated with this exact
          # external call. The interpreter does not infer database behavior
          # from a method name or assume an unobserved call is read-only.
          if response.key?('db_changes')
            changes = response['db_changes']
            unless changes.is_a?(Array)
              raise MissingObservation, 'external db_changes response must be an array'
            end
            events << ['db_changes', label, name, changes]
          end
          if response.keys.all? { |key| %w[exception db_changes].include?(key) } && response.key?('exception') && response['exception'].is_a?(String)
            raise Raised, response['exception']
          elsif response.keys.all? { |key| %w[value db_changes].include?(key) } && response.key?('value')
            response = response['value']
          else
            raise MissingObservation, 'external response must select one value or exception'
          end
        end
        response
      end

      def exception_name(node)
        return 'RuntimeError' unless node
        if node.is_a?(Prism::CallNode) && node.receiver.nil?
          node.name.to_s
        elsif node.is_a?(Prism::ConstantReadNode)
          node.name.to_s
        else
          raise ArgumentError, 'only direct exception classes are supported'
        end
      end
    end
  end
end
