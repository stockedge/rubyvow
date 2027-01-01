# frozen_string_literal: true

require_relative '../frontend/source'
require_relative '../ir/expression'
require_relative '../verification/z3'

module RubyVow
  module Analysis
    # Finite contract-driven synthesis over the Integer/Bool expression IR.
    # A reported candidate satisfies every postcondition for every input
    # admitted by the preconditions according to Z3; it is never auto-approved.
    class ContractSynthesis
      def synthesize(source:, target:, max_candidates: 10_000, counterexamples: [])
        return result('UNKNOWN', [], ['max_candidates must be a positive integer']) unless max_candidates.is_a?(Integer) && max_candidates.positive?

        parsed = Frontend::Source.new('input.rbv', source.to_s).parse
        method = parsed.methods.find { |item| item[:target] == target.to_s }
        return result('UNKNOWN', [], parsed.errors.map { |error| error[:message] }) unless method && parsed.errors.empty?
        return result('UNKNOWN', [], ['target must return Integer or Bool']) unless %w[Integer Bool].include?(method[:return_type])
        unsupported_clause = method[:clauses].find { |clause| !%w[pure requires ensures].include?(clause[:kind]) }
        return result('UNKNOWN', [], ["unsupported synthesis clause #{unsupported_clause[:kind]}"]) if unsupported_clause

        params = method[:params]
        unless params.all? { |param| %w[Integer Bool].include?(param[:type]) }
          return result('UNKNOWN', [], ['only Integer and Bool parameters are supported'])
        end
        requires = method[:clauses].select { |clause| clause[:kind] == 'requires' }.map { |clause| clause[:text] }
        ensures = method[:clauses].select { |clause| clause[:kind] == 'ensures' }.map { |clause| clause[:text] }
        return result('UNKNOWN', [], ['at least one ensures clause is required']) if ensures.empty?

        types = params.to_h { |param| [param[:name], param[:type] == 'Integer' ? :integer : :boolean] }
        pre = parse_expression(requires.empty? ? 'true' : requires.map { |item| "(#{item})" }.join(' && '), types, :boolean)
        posts = ensures.map { |item| parse_expression(item, types.merge('result' => method[:return_type] == 'Integer' ? :integer : :boolean), :boolean) }
        return result('UNKNOWN', [], ['unsupported or ill-typed contract expression']) unless pre && posts.all?

        declarations = params.map { |param| "(declare-const #{param[:name]} #{param[:type] == 'Integer' ? 'Int' : 'Bool'})" }.join("\n")
        solver = Verification::Z3.new
        domain = solver.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{pre.smt})")
        return result('CONTRADICTORY_SPEC', [], ['requires clauses admit no input'], { 'domain' => domain[:detail] }) if domain[:status] == :unsat
        return result('UNKNOWN', [], ['could not establish that the input domain is nonempty'], { 'domain' => domain[:detail] }) unless domain[:status] == :sat

        result_sort = method[:return_type] == 'Integer' ? 'Int' : 'Bool'
        consistency = solver.check_unsat("(set-logic ALL)\n#{declarations}\n(declare-const result #{result_sort})\n(assert #{pre.smt})\n#{posts.map { |post| "(assert #{post.smt})" }.join("\n")}")
        return result('CONTRADICTORY_SPEC', [], ['postconditions cannot hold for any result on the admitted domain'], { 'consistency' => consistency[:detail] }) if consistency[:status] == :unsat
        return result('UNKNOWN', [], ['could not establish contract consistency'], { 'consistency' => consistency[:detail] }) unless consistency[:status] == :sat
        post_conjunction = posts.map(&:smt).join(' ')
        coverage = solver.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{pre.smt})\n(assert (not (exists ((result #{result_sort})) (and #{post_conjunction}))))")
        return result('CONTRADICTORY_SPEC', [], ['some admitted input has no result satisfying all postconditions'], { 'input_coverage' => coverage[:detail] }) if coverage[:status] == :sat
        return result('UNKNOWN', [], ['could not establish postcondition coverage'], { 'input_coverage' => coverage[:detail] }) unless coverage[:status] == :unsat

        examples = validate_counterexamples(counterexamples, params, pre)
        return result('UNKNOWN', [], ['counterexamples must be string-keyed Integer/Bool input hashes satisfying requires'], {}) unless examples
        replay_inputs = (examples + concrete_inputs(params).select { |input| pre.evaluate(input) }).uniq

        constants = (requires + ensures).flat_map { |text| text.scan(/(?<![A-Za-z_])\d+/).map { |value| Integer(value, 10) } }
        expressions = grammar(params, method[:return_type], constants).take(max_candidates + 1)
        truncated = expressions.length > max_candidates
        expressions = expressions.take(max_candidates)
        candidates = []
        solver_unknown = nil
        checked_candidates = 0
        expressions.each do |text|
          checked_candidates += 1
          expr = parse_expression(text, types, method[:return_type] == 'Integer' ? :integer : :boolean)
          next unless expr
          next unless replay_inputs.all? { |input| replay_posts(posts, input, expr) }
          next unless posts.each_with_index.all? do |_post, post_index|
            instantiated = ensures.fetch(post_index).gsub(/\bresult\b/, "(#{text})")
            obligation = parse_expression(instantiated, types, :boolean)
            next false unless obligation
            checked = solver.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{pre.smt})\n(assert (not #{obligation.smt}))")
            if checked[:status] == :unknown
              solver_unknown ||= checked[:detail]
              false
            else
              checked[:status] == :unsat
            end
          end
          # Input counterexamples are preserved as evidence and independently
          # replayed against the candidate without evaluating Ruby source.
          candidates << text
          break if candidates.length > 1
        end
        status = if candidates.length > 1
                   'AMBIGUOUS'
                 elsif truncated
                   'SEARCH_LIMIT'
                 elsif solver_unknown
                   'UNKNOWN'
                 elsif candidates.empty?
                   'NO_CANDIDATE'
                 elsif candidates.length == 1
                   'UNIQUE_CANDIDATE'
                 else
                   'AMBIGUOUS'
                 end
        evidence = { 'checked_candidates' => checked_candidates,
          'grammar_complete' => !truncated && status != 'AMBIGUOUS', 'ambiguous_witnesses_found' => candidates.length > 1,
          'counterexamples' => examples.length, 'domain' => 'nonempty' }
        evidence['universal_postconditions'] = true if candidates.any? && !solver_unknown
        result(status, candidates, solver_unknown ? [solver_unknown] : [], evidence)
      rescue IR::ParseError, ArgumentError, KeyError => error
        result('UNKNOWN', [], [error.message])
      end

      private

      def parse_expression(text, types, expected)
        expression = IR::Expression.new(text)
        expression if expression.inferred_type(expression.tree, types) == expected
      rescue IR::ParseError
        nil
      end

      def validate_counterexamples(counterexamples, params, pre)
        return nil unless counterexamples.is_a?(Array)
        counterexamples.map do |entry|
          return nil unless entry.is_a?(Hash) && entry.keys.all? { |key| key.is_a?(String) }
          return nil unless entry.keys.sort == params.map { |param| param[:name] }.sort
          return nil unless params.all? { |param| valid_value?(entry[param[:name]], param[:type]) }
          return nil unless pre.evaluate(entry)
          entry
        end
      rescue KeyError, TypeError
        nil
      end

      def valid_value?(value, type)
        type == 'Integer' ? value.is_a?(Integer) : value.equal?(true) || value.equal?(false)
      end

      def replay_posts(posts, input, expression)
        value = expression.evaluate(input)
        posts.all? { |post| post.evaluate(input.merge('result' => value)) == true }
      rescue KeyError, TypeError, ZeroDivisionError
        false
      end

      def concrete_inputs(params)
        rows = [{}]
        params.each do |param|
          values = param[:type] == 'Integer' ? [-2, -1, 0, 1, 2] : [false, true]
          rows = rows.flat_map { |row| values.map { |value| row.merge(param[:name] => value) } }.take(256)
        end
        rows
      end

      def grammar(params, return_type, constants = [])
        return enum_for(:grammar, params, return_type, constants) unless block_given?
        integers = params.select { |param| param[:type] == 'Integer' }.map { |param| param[:name] }
        booleans = params.select { |param| param[:type] == 'Bool' }.map { |param| param[:name] }
        ints = (integers + %w[0 1 -1] + constants.map(&:to_s)).uniq
        predicates = predicate_terms(integers, ints, booleans)
        seen = {}
        emit = lambda do |candidate|
          next if seen[candidate]
          seen[candidate] = true
          yield candidate
        end
        if return_type == 'Bool'
          predicates.each { |candidate| emit.call(candidate) }
          boolean_atoms = booleans.uniq
          boolean_atoms.each_with_index do |left, left_index|
            boolean_atoms.each_with_index do |right, right_index|
              next unless left_index < right_index
              %w[&& ||].each { |op| emit.call("(#{left} #{op} #{right})") }
            end
            emit.call("(!#{left})")
          end
        else
          ints.each { |candidate| emit.call(candidate) }
          ints.each do |left|
            ints.each do |right|
              %w[+ -].each { |op| emit.call("(#{left} #{op} #{right})") }
            end
          end
          predicates.each do |condition|
            ints.each do |yes_value|
              ints.each do |no_value|
                next if yes_value == no_value
                emit.call("(#{condition} ? #{yes_value} : #{no_value})")
              end
            end
          end
        end
      end

      def predicate_terms(integers, ints, booleans)
        return enum_for(:predicate_terms, integers, ints, booleans) unless block_given?
        (booleans + %w[true false]).uniq.each { |term| yield term }
        integers.each do |left|
          ints.each do |right|
            %w[< <= > >= ==].each { |op| yield "(#{left} #{op} #{right})" }
          end
        end
      end

      def result(status, candidates, reasons, evidence = {})
        { 'status' => status, 'candidates' => candidates, 'approved' => false,
          'proof_status' => 'NOT_PROVED', 'reasons' => reasons, 'evidence' => evidence }
      end
    end
  end
end
