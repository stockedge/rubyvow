# frozen_string_literal: true

module RubyVow
  module Verification
    # RV16 scalar-state adapter. It lowers the documented balance operations to
    # the integer kernel and refuses every write outside the modifies set.
    class StateChecker
      def check(source)
        lines = source.lines.map(&:strip)
        return error('STATE_PUBLICATION', 'A mutable state receiver cannot be published before an invariant check') if lines.any? { |line| line == 'yield self' || line == 'return self' }
        class_line = lines.index { |line| line.match?(/\Averified\s+class\s+[A-Z]\w*\z/) }
        return error('UNSUPPORTED_STATE_CLASS', 'Expected verified class') unless class_line
        verified_methods = lines.count { |line| line.match?(/\Averified def\s+/) }
        return error('STATE_MULTIPLE_METHODS', 'The scalar-state adapter handles exactly one verified method per class') unless verified_methods == 1
        fields = lines[class_line + 1..].take_while { |line| !line.start_with?('verified def') && line != 'end' }.filter_map do |line|
          match = line.match(/\A(@[a-z_]\w*):\s*Integer\z/)
          match && match[1]
        end
        return error('STATE_FIELDS_MISSING', 'verified class needs Integer state fields') if fields.empty?
        invariant_clauses = lines[class_line + 1..].take_while { |line| !line.start_with?('verified def') }.grep(/\Ainvariant\s+/).map { |line| { kind: 'requires', text: lower_fields(line.delete_prefix('invariant ')), line: class_line + 1 } }
        method_index = lines.index { |line| line.start_with?('verified def') }
        return error('STATE_METHOD_MISSING', 'State class needs a verified operation') unless method_index
        header = lines[method_index].match(/\Averified def\s+(?:self\.)?([a-z_]\w*)\((.*?)\)\s*->\s*Integer\z/)
        return error('UNSUPPORTED_STATE_METHOD', 'Expected an Integer-returning typed state method') unless header
        target, params_text = header.captures
        params = params_text.split(',').map do |item|
          match = item.strip.match(/\A([a-z_]\w*):\s*Integer\z/)
          return error('UNSUPPORTED_STATE_PARAMETERS', 'State operation parameters must be Integers') unless match
          { name: match[1], type: 'Integer' }
        end
        clauses = []
        statements = []
        modifies = []
        method_index.upto(lines.length - 1) do |i|
          line = lines[i]
          break if i > method_index && line == 'end'
          if (clause = line.match(/\A(requires|ensures|fails)\s+(.+)\z/))
            clauses << { kind: clause[1], text: clause[2], line: i + 1 }
          elsif (clause = line.match(/\Aensures_on\s+([A-Z]\w*)\s*,\s*(.+)\z/))
            clauses << { kind: 'ensures_on', exception: clause[1], text: clause[2], line: i + 1 }
          elsif (clause = line.match(/\Amodifies\s+(.+)\z/))
            modifies = clause[1].split(',').map(&:strip)
          elsif !line.empty? && line != 'pure' && !line.start_with?('verified def') && line != 'end'
            statements << line
          end
        end
        return error('STATE_PUBLICATION', 'A mutable state receiver cannot be published before an invariant check') if statements.any? { |line| line == 'yield self' || line == 'return self' }
        assignments = statements.filter_map { |line| line[/\A(@[a-z_]\w*)\s*=/, 1] }
        undeclared = assignments - modifies
        return error('MODIFIES_VIOLATION', "Writes outside modifies: #{undeclared.join(', ')}") unless undeclared.empty?
        return error('MODIFIES_MISSING', 'Every state write must be declared in modifies') unless assignments.empty? || (assignments - modifies).empty?
        balance = fields.first
        param_names = params.map { |param| param[:name] }
        body_assignment = statements.find { |line| line.start_with?("#{balance} =") }
        return error('MISSING_STATE_POSTCONDITION', 'A normal state operation needs an ensures clause') if clauses.none? { |clause| clause[:kind] == 'ensures' } && clauses.none? { |clause| clause[:kind] == 'fails' }
        return error('MISSING_EXCEPTION_POST', 'Every fails declaration needs an ensures_on clause') if clauses.any? { |clause| clause[:kind] == 'fails' } && clauses.none? { |clause| clause[:kind] == 'ensures_on' }
        synthetic_params = [{ name: 'balance', type: 'Integer' }] + params
        pre = invariant_clauses + clauses.select { |clause| clause[:kind] == 'requires' }.map { |clause| clause.merge(text: lower_fields(clause[:text])) }
        normalized = clauses.map do |clause|
          next clause unless %w[ensures ensures_on].include?(clause[:kind])
          text = clause[:text].gsub(/old\(#{Regexp.escape(balance)}\)/, '__entry_balance__')
          state_value = if body_assignment
                          "(#{lower_fields(body_assignment.split('=', 2).last.strip)})"
                        else
                          'balance'
                        end
          text = text.gsub(Regexp.new("#{Regexp.escape(balance)}(?!\\w)"), state_value)
          text = lower_fields(text).gsub('__entry_balance__', 'balance')
          clause.merge(text: text)
        end
        exit_invariants = clauses.any? { |clause| clause[:kind] == 'ensures' } ? invariant_clauses.map do |clause|
          state_value = body_assignment ? "(#{lower_fields(body_assignment.split('=', 2).last.strip)})" : 'balance'
          clause.merge(kind: 'ensures', text: clause[:text].gsub(/\bbalance\b/, state_value))
        end : []
        raises = statements.select { |line| line.start_with?('raise ') }
        if body_assignment && raises.any?
          return error('UNSUPPORTED_STATE_BODY', 'The supported exceptional mutation control is one state write followed by one direct raise') unless statements.length == 2 && statements.first == body_assignment && statements.last == raises.first
        elsif body_assignment
          return error('UNSUPPORTED_STATE_BODY', 'The supported normal exit is one scalar assignment followed by returning that field') unless statements == [body_assignment, balance]
        elsif raises.any?
          return error('UNSUPPORTED_STATE_BODY', 'The supported exceptional exit is one direct raise') unless statements == [raises.first]
        end
        body = if raises.any?
                 lower_fields(statements.find { |line| line.start_with?('raise ') })
               elsif body_assignment
                 lower_fields(body_assignment.split('=', 2).last.strip)
               else
                 return error('UNSUPPORTED_STATE_BODY', 'Expected one scalar assignment or a direct raise')
               end
        if raises.any? && body_assignment
          rhs = lower_fields(body_assignment.split('=', 2).last.strip)
          candidate = state_mutation_counterexample(rhs, synthetic_params, pre)
          if candidate
            return { status: 'REFUTED', target: [target], obligations: [{ id: "#{target}:exception_state", claim: 'exception exit preserves scalar state', status: 'REFUTED', backend: 'independent_state_replay', assurance: 'bounded_concrete_replay', counterexample: candidate, reason_codes: ['STATE_CHANGED_BEFORE_RAISE'] }], errors: [] }
          end
        end
        normalized_posts = normalized.reject { |clause| clause[:kind] == 'requires' } + exit_invariants
        method = { mode: 'verified', target: target, params: synthetic_params, return_type: 'Integer', types: {}, specfuns: {}, clauses: pre + normalized_posts, body: body, header_line: method_index + 1, body_line: method_index + 1 }
        result = Checker.new(method, Digest::SHA256.hexdigest(source), 'state').run
        return error('NO_STATE_OBLIGATIONS', 'State checker produced no postcondition obligations') if result[:obligations].empty?
        result[:obligations].each do |obligation|
          next unless obligation[:status] == 'SMT_VALID'
          obligation[:status] = 'CONDITIONAL'
          obligation[:scope] = 'translated_state_ir'
          obligation[:assurance] = 'kernel_checked_generated_model'
          obligation[:assumptions] = ['exact recognized scalar-state source lowering']
          obligation[:reason_codes] = ['TRANSLATION_TCB']
        end
        status = if result[:errors].any?
                   'ERROR'
                 elsif result[:obligations].any? { |obligation| obligation[:status] == 'REFUTED' }
                   'REFUTED'
                 elsif result[:obligations].all? { |obligation| obligation[:status] == 'CONDITIONAL' }
                   'CONDITIONAL'
                 else
                   'UNKNOWN'
                 end
        result.merge(status: status, target: [target])
      rescue IR::ParseError => e
        error('STATE_CONTRACT_UNSUPPORTED', e.message)
      end

      private

      def lower_fields(text) = text.gsub(/@([a-z_]\w*)/, '\\1')
      def state_mutation_counterexample(rhs, params, pre_clauses)
        pre = IR::Expression.new(pre_clauses.map { |clause| "(#{clause[:text]})" }.join(' && '))
        update = IR::Expression.new(rhs)
        values = (-10..10).to_a
        recurse = lambda do |index, env|
          if index == params.length
            return nil unless pre.evaluate(env) == true
            next_balance = update.evaluate(env)
            return { entry: env, exit_balance: next_balance, expected_balance: env['balance'] } unless next_balance == env['balance']
            return nil
          end
          values.each do |value|
            result = recurse.call(index + 1, env.merge(params[index][:name] => value))
            return result if result
          end
          nil
        end
        recurse.call(0, {})
      end
      def error(code, message) = { status: 'ERROR', obligations: [], errors: [{ code: code, message: message }] }
    end
  end
end
