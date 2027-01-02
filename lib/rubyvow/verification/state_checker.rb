# frozen_string_literal: true

require 'digest'
require 'prism'
require 'set'

module RubyVow
  module Verification
    # RV16's supported source model is intentionally limited to scalar Integer
    # fields, one initializer, and straight-line public operations. Every
    # accepted boundary is derived from the source declarations and every
    # recognized method body; unsupported control flow fails closed.
    class StateChecker
      class UnsupportedStateSyntax < StandardError; end

      def check(source)
        lines = source.lines.map(&:strip)
        class_matches = lines.each_index.select { |index| lines[index].match?(/\Averified\s+class\s+[A-Z]\w*(?:::[A-Z]\w*)*\z/) }
        return error('UNSUPPORTED_STATE_CLASS', 'Expected exactly one verified class') unless class_matches.length == 1
        class_index = class_matches.first
        method_indices = lines.each_index.select { |index| lines[index].match?(/\Averified\s+def\s+/) }
        return error('STATE_METHOD_MISSING', 'Verified state class needs methods after its declarations') if method_indices.empty?

        all_defs = lines.count { |line| line.match?(/\A(?:verified\s+)?def\s+/) }
        return error('STATE_UNVERIFIED_METHOD', 'Every method on a verified scalar-state class must be covered') unless all_defs == method_indices.length
        return error('STATE_METHOD_MISSING', 'Verified state class needs methods after its declarations') if method_indices.first <= class_index

        declarations = lines[(class_index + 1)...method_indices.first]
        fields = []
        invariant_clauses = []
        declarations.each_with_index do |line, offset|
          next if line.empty? || line.start_with?('#')
          if (field = line.match(/\A(@[a-z_]\w*):\s*Integer\z/))
            fields << field[1]
          elsif (invariant = line.match(/\Ainvariant\s+(.+)\z/))
            invariant_clauses << { kind: 'invariant', text: invariant[1], line: class_index + offset + 2 }
          else
            return error('UNSUPPORTED_STATE_DECLARATION', "Unsupported class declaration: #{line}")
          end
        end
        return error('STATE_FIELDS_MISSING', 'verified class needs Integer state fields') if fields.empty?
        return error('DUPLICATE_STATE_FIELD', 'State field declarations must be unique') unless fields.uniq.length == fields.length
        return error('STATE_INVARIANT_MISSING', 'verified scalar-state class needs at least one invariant') if invariant_clauses.empty?

        parsed_methods = method_indices.map { |index| parse_method(lines, index) }
        return parsed_methods.find { |item| item[:error] }.fetch(:error) if parsed_methods.any? { |item| item[:error] }
        method_names = parsed_methods.map { |method| method[:name] }
        return error('STATE_DUPLICATE_METHOD', 'Verified state method names must be unique') unless method_names.uniq.length == method_names.length
        initializer = parsed_methods.find { |method| method[:name] == 'initialize' }
        return error('STATE_INITIALIZER_MISSING', 'A verified scalar-state class needs an explicit initialize method') unless initializer
        operations = parsed_methods.reject { |method| method[:name] == 'initialize' }
        return error('STATE_OPERATION_MISSING', 'A verified scalar-state class needs at least one public operation') if operations.empty?

        init_result = check_initializer(initializer, fields, invariant_clauses, source)
        return init_result if init_result[:status] == 'ERROR'
        operation_results = operations.map { |operation| check_operation(operation, fields, invariant_clauses, source) }
        operation_error = operation_results.find { |result| result[:status] == 'ERROR' }
        return operation_error if operation_error

        obligations = Array(init_result[:obligations]) + operation_results.flat_map { |result| Array(result[:obligations]) }
        status = if obligations.any? { |obligation| obligation[:status] == 'REFUTED' }
                   'REFUTED'
                 elsif obligations.any? { |obligation| obligation[:status] == 'UNKNOWN' }
                   'UNKNOWN'
                 elsif obligations.all? { |obligation| obligation[:status] == 'CONDITIONAL' }
                   'CONDITIONAL'
                 else
                   'UNKNOWN'
                 end
        { status: status, target: operations.map { |operation| operation[:name] }, obligations: obligations, errors: [],
          state_boundaries: init_result[:state_boundaries] + operation_results.flat_map { |result| result[:state_boundaries] },
          state_snapshot: { kind: 'entry_scalar_value_copy', fields: fields.map { |field| field.delete_prefix('@') },
                            alias_free: true } }
      rescue IR::ParseError => e
        error('STATE_CONTRACT_UNSUPPORTED', e.message)
      rescue UnsupportedStateSyntax => e
        error('UNSUPPORTED_STATE_BODY', e.message)
      end

      private

      def parse_method(lines, start)
        header = lines[start].match(/\Averified\s+def\s+(?:self\.)?([a-z_]\w*)\((.*?)\)\s*->\s*Integer\z/)
        return { error: error('UNSUPPORTED_STATE_METHOD', 'Expected an Integer-returning typed state method') } unless header
        finish = ((start + 1)...lines.length).find { |index| lines[index] == 'end' }
        return { error: error('UNCLOSED_STATE_METHOD', "Method #{header[1]} has no closing end") } unless finish

        params = header[2].strip.empty? ? [] : header[2].split(',').map do |item|
          match = item.strip.match(/\A([a-z_]\w*):\s*Integer\z/)
          raise UnsupportedStateSyntax, 'State method parameters must be Integers' unless match
          { name: match[1], type: 'Integer' }
        end
        clauses = []
        statements = []
        modifies = []
        lines[(start + 1)...finish].each_with_index do |line, offset|
          line_number = start + offset + 2
          next if line.empty? || line.start_with?('#') || line == 'pure'
          if line.match?(/\A(?:if|unless|case|begin|while|until|for|\w+\s+do)\b/)
            raise UnsupportedStateSyntax, 'Branches, loops, and nested blocks are outside the scalar-state subset'
          elsif (clause = line.match(/\A(requires|ensures|fails)\s+(.+)\z/))
            clauses << { kind: clause[1], text: clause[2], line: line_number }
          elsif (clause = line.match(/\Aensures_on\s+([A-Z]\w*)\s*,\s*(.+)\z/))
            clauses << { kind: 'ensures_on', exception: clause[1], text: clause[2], line: line_number }
          elsif (clause = line.match(/\Amodifies\s+(.+)\z/))
            modifies = clause[1].split(',').map(&:strip)
          else
            statements << line
          end
        end
        publication = statements.map { |statement| receiver_publication?(statement) }
        if publication.include?(true)
          return { error: error('STATE_PUBLICATION', 'A mutable state receiver cannot be published before an invariant check') }
        end
        raise UnsupportedStateSyntax, 'State statement could not be parsed for receiver publication analysis' if publication.include?(:unsupported)
        { name: header[1], params: params, clauses: clauses, statements: statements,
          modifies: modifies, header_line: start + 1 }
      rescue UnsupportedStateSyntax => e
        { error: error('UNSUPPORTED_STATE_BODY', e.message) }
      end

      def check_initializer(method, fields, invariants, source)
        raise UnsupportedStateSyntax, 'Initializer cannot use old state or declare exception exits' if
          method[:clauses].any? { |clause| %w[fails ensures_on].include?(clause[:kind]) }
        ensure_parameter_names!(method[:params], [])
        assignments = assignment_map(method[:statements], fields)
        raise UnsupportedStateSyntax, 'Initializer must assign every scalar field exactly once' unless assignments.keys.sort == fields.sort
        raise UnsupportedStateSyntax, 'Initializer assignments cannot read uninitialized fields' if assignments.values.any? { |value| value.match?(/@[a-z_]\w*/) }
        returned_field = method[:statements].last.to_s.match(/\A(@[a-z_]\w*)\z/)&.captures&.first
        raise UnsupportedStateSyntax, 'Initializer must finish by returning one initialized field value' unless returned_field && fields.include?(returned_field)
        expected = assignments.keys.sort + [returned_field]
        actual = method[:statements].map { |line| line[/\A(@[a-z_]\w*)\s*=/, 1] }.compact.sort + [returned_field]
        raise UnsupportedStateSyntax, 'Initializer body must contain only field assignments and a final field value' unless actual == expected
        frame_error = validate_modifies!(method, fields, assignments.keys)
        return frame_error if frame_error

        state_values = assignments.transform_values { |value| lower_fields(value) }
        body = state_values.fetch(returned_field)
        pre = method[:clauses].select { |clause| clause[:kind] == 'requires' }.map do |clause|
          raise UnsupportedStateSyntax, 'Initializer preconditions cannot read uninitialized fields' if clause[:text].match?(/@[a-z_]\w*|\bold\s*\(/)
          clause
        end
        posts = method[:clauses].select { |clause| clause[:kind] == 'ensures' }.map do |clause|
          state_post(clause, normalize_expression(clause[:text], fields, state_values, allow_old: false), fields)
        end
        invariant_posts = invariants.map do |clause|
          state_post({ kind: 'ensures', line: clause[:line] },
            normalize_expression(clause[:text], fields, state_values, allow_old: false), fields,
            source_text: clause[:text])
        end
        raise UnsupportedStateSyntax, 'Initializer must establish class invariants on normal completion' if invariant_posts.empty?
        result = run_checker(method, method[:params], pre + posts + invariant_posts, body, source)
        attach_boundary(result, 'initialization', 'normal_exit', fields, [] )
        result[:state_boundaries] = [boundary('initialization', method[:name], invariants, 'proved_from_initializer_body'),
                                     boundary('normal_exit', method[:name], invariants, 'proved_from_initializer_body')]
        result
      end

      def check_operation(method, fields, invariants, source)
        ensure_parameter_names!(method[:params], fields)
        assignments = assignment_map(method[:statements], fields)
        frame_error = validate_modifies!(method, fields, assignments.keys)
        return frame_error if frame_error
        raise UnsupportedStateSyntax, 'The scalar operation subset permits at most one field assignment' if assignments.length > 1

        raise_line = method[:statements].find { |line| line.match?(/\Araise\s+[A-Z]\w*\z/) }
        if raise_line
          exception = raise_line.delete_prefix('raise ')
          declared = method[:clauses].select { |clause| clause[:kind] == 'fails' }.flat_map { |clause| clause[:text].split(',').map(&:strip) }
          raise UnsupportedStateSyntax, 'Raised exception must be declared by fails' unless declared.include?(exception)
          raise UnsupportedStateSyntax, 'Exceptional state operation permits one optional assignment followed by raise' unless method[:statements].length == assignments.length + 1 && method[:statements].last == raise_line
          unless declared.all? { |name| method[:clauses].any? { |clause| clause[:kind] == 'ensures_on' && clause[:exception] == name } }
            return error('MISSING_EXCEPTION_POST', 'Every fails declaration needs an ensures_on clause')
          end
          raise UnsupportedStateSyntax, 'An exception-only operation needs fails and ensures_on' if declared.empty?
        else
          field_return = method[:statements].last.to_s.match(/\A(@[a-z_]\w*)\z/)&.captures&.first
          raise UnsupportedStateSyntax, 'A normal operation must return a scalar field' unless field_return && fields.include?(field_return)
          expected_assignments = method[:statements][0...-1]
          raise UnsupportedStateSyntax, 'Normal operation body permits one assignment followed by a field return' unless
            expected_assignments.length == assignments.length && expected_assignments.all? { |line| line.match?(/\A@[a-z_]\w*\s*=/) }
          if assignments.any? && assignments.keys != [field_return]
            raise UnsupportedStateSyntax, 'Normal operation must return its assigned field'
          end
          return error('MISSING_STATE_POSTCONDITION', 'A normal state operation needs an ensures clause') unless method[:clauses].any? { |clause| clause[:kind] == 'ensures' }
        end

        entry_values = fields.to_h { |field| [field, field.delete_prefix('@')] }
        current_values = entry_values.merge(assignments.transform_values { |value| lower_fields(value) })
        pre = invariants.map do |clause|
          { kind: 'requires', text: normalize_expression(clause[:text], fields, entry_values, allow_old: false), line: clause[:line] }
        end
        pre.concat(method[:clauses].select { |clause| clause[:kind] == 'requires' }.map do |clause|
          clause.merge(text: normalize_expression(clause[:text], fields, entry_values, allow_old: false))
        end)
        posts = method[:clauses].select { |clause| %w[ensures ensures_on].include?(clause[:kind]) }.map do |clause|
          state_post(clause, normalize_expression(clause[:text], fields, current_values, allow_old: true), fields)
        end
        if raise_line
          invariant_posts = method[:clauses].select { |clause| clause[:kind] == 'fails' }.flat_map do |clause|
            clause[:text].split(',').map(&:strip).map do |exception|
              state_post({ kind: 'ensures_on', exception: exception, line: clause[:line] },
                invariants.map { |inv| normalize_expression(inv[:text], fields, current_values, allow_old: false) }.join(' && '),
                fields, source_text: invariants.map { |inv| inv[:text] }.join(' && '))
            end
          end
        else
          invariant_posts = invariants.map do |clause|
            state_post({ kind: 'ensures', line: clause[:line] },
              normalize_expression(clause[:text], fields, current_values, allow_old: false), fields,
              source_text: clause[:text])
          end
        end
        clauses = pre + posts + invariant_posts
        exception_model = nil
        if raise_line
          declared = method[:clauses].select { |clause| clause[:kind] == 'fails' }.flat_map { |clause| clause[:text].split(',').map(&:strip) }
          raise UnsupportedStateSyntax, 'A straight-line exceptional operation must declare exactly its raised exception' unless declared == [raise_line.delete_prefix('raise ')]
          # Checker proves the state relation as an ordinary postcondition over
          # the exact source-derived state value. The explicit source raise is
          # separately recorded; this is not a claim that the Ruby call returns.
          clauses = pre + posts.map { |clause| clause[:kind] == 'ensures_on' ? clause.merge(kind: 'ensures') : clause } +
            invariant_posts.map { |clause| clause.merge(kind: 'ensures') }
          body = current_values.fetch(fields.first)
          exception_model = { source_exit: 'raise', exception: raise_line.delete_prefix('raise '),
                              state_relation: 'exact recognized scalar state value at the raise site' }
        else
          body = current_values.fetch(field_return)
        end
        if raise_line && assignments.any?
          candidate = state_mutation_counterexample(assignments, fields, method[:params], pre)
          if candidate
            return { status: 'REFUTED', target: [method[:name]], obligations: [{ id: "#{method[:name]}:exception_state", claim: 'exception exit preserves old scalar state', status: 'REFUTED', backend: 'independent_state_replay', assurance: 'bounded_concrete_replay', counterexample: candidate, reason_codes: ['STATE_CHANGED_BEFORE_RAISE'], state_boundaries: ['public_entry', 'exception_exit'] }], errors: [], state_boundaries: [] }
          end
        end
        state_params = fields.map { |field| { name: field.delete_prefix('@'), type: 'Integer' } }
        result = run_checker(method, state_params + method[:params], clauses, body, source, fields: fields,
                             exception_model: exception_model)
        boundaries = raise_line ? ['public_entry', 'exception_exit'] : ['public_entry', 'normal_exit']
        attach_boundary(result, *boundaries, fields, fields - assignments.keys)
        result[:state_boundaries] = boundaries.map { |kind| boundary(kind, method[:name], invariants, kind == 'public_entry' ? 'entry_assumption_required' : 'obligation_added_to_contract') }
        result
      end

      def run_checker(method, params, clauses, body, source, fields: [], exception_model: nil)
        checker_method = { mode: 'verified', target: method[:name], params: params,
                           return_type: 'Integer', types: {}, specfuns: {}, clauses: clauses,
                           state_postcondition_origins: clauses.select { |clause| clause[:kind] == 'ensures' }.map { |clause| clause[:state_origin] },
                           body: body, header_line: method[:header_line], body_line: method[:header_line] }
        result = Checker.new(checker_method, Digest::SHA256.hexdigest(source), "state.#{method[:name]}").run
        result[:obligations].each do |obligation|
          next unless obligation[:status] == 'SMT_VALID'
          obligation[:status] = 'CONDITIONAL'
          obligation[:scope] = 'translated_state_ir'
          obligation[:assurance] = 'kernel_checked_generated_model'
          obligation[:assumptions] = ['exact recognized scalar-state source lowering', 'Integer state snapshots are copied immutable values']
          obligation[:reason_codes] = ['TRANSLATION_TCB']
          if exception_model
            obligation[:assumptions] << 'exact straight-line source raises the declared exception at the modeled state value'
            obligation[:evidence].delete(:entry_exit_witness)
            obligation[:evidence][:source_exception_exit_model] = exception_model
          end
        end
        result
      end

      def assignment_map(statements, fields)
        assignments = statements.filter_map do |line|
          match = line.match(/\A(@[a-z_]\w*)\s*=\s*(.+)\z/)
          [match[1], match[2]] if match
        end
        names = assignments.map(&:first)
        raise UnsupportedStateSyntax, 'State assignments must target declared fields' unless (names - fields).empty?
        raise UnsupportedStateSyntax, 'A state field may be assigned only once on a straight-line path' unless names.uniq.length == names.length
        assignments.to_h
      end

      def validate_modifies!(method, fields, writes)
        unknown = method[:modifies] - fields
        return error('MODIFIES_VIOLATION', "modifies names undeclared fields: #{unknown.join(', ')}") unless unknown.empty?
        undeclared = writes - method[:modifies]
        return error('MODIFIES_VIOLATION', "Writes outside modifies: #{undeclared.join(', ')}") unless undeclared.empty?
        nil
      end

      def receiver_publication?(source)
        parsed = Prism.parse("def __rubyvow_state_probe;\n#{source}\nend\n")
        return :unsupported unless parsed.success?
        probe = parsed.value.statements.body.first
        body = probe.is_a?(Prism::DefNode) ? probe.body&.body || [] : []
        body.any? { |node| publication_node?(node, root: true) }
      rescue StandardError
        :unsupported
      end

      def publication_node?(node, root: false)
        case node
        when Prism::SelfNode
          root
        when Prism::ReturnNode
          contains_self?(node.arguments)
        when Prism::YieldNode
          contains_self?(node.arguments)
        when Prism::CallNode
          Array(node.arguments&.arguments).any? { |argument| contains_self?(argument) } ||
            (node.block && contains_self?(node.block))
        when Prism::InstanceVariableWriteNode
          contains_self?(node.value)
        else
          false
        end
      end

      def contains_self?(node)
        return false unless node
        return true if node.is_a?(Prism::SelfNode)
        node.respond_to?(:child_nodes) && node.child_nodes.compact.any? { |child| contains_self?(child) }
      end

      def ensure_parameter_names!(params, fields)
        names = params.map { |param| param[:name] }
        field_names = fields.map { |field| field.delete_prefix('@') }
        raise UnsupportedStateSyntax, 'State parameters cannot shadow field snapshot names' unless (names & field_names).empty?
        raise UnsupportedStateSyntax, 'State parameter names must be unique' unless names.uniq.length == names.length
      end

      def normalize_expression(text, fields, current_values, allow_old:)
        normalized = text.gsub(/old\((@[a-z_]\w*)\)/) do
          raise UnsupportedStateSyntax, 'old snapshots are unavailable during initialization' unless allow_old
          field = Regexp.last_match(1)
          raise UnsupportedStateSyntax, "Unknown state field #{field}" unless fields.include?(field)
          field.delete_prefix('@')
        end
        normalized.gsub(/@[a-z_]\w*/) do |field|
          raise UnsupportedStateSyntax, "Unknown state field #{field}" unless fields.include?(field)
          current_values.fetch(field) { raise UnsupportedStateSyntax, "No source-derived state value for #{field}" }
        end
      end

      def attach_boundary(result, *boundaries, fields, preserved)
        result[:obligations].each do |obligation|
          obligation[:state_boundaries] = boundaries
          obligation[:state_fields] = fields
          obligation[:frame_preserved_fields] = preserved
          obligation[:state_snapshot] = { kind: 'entry_scalar_value_copy', fields: fields.map { |field| field.delete_prefix('@') }, alias_free: true }
        end
      end

      def boundary(kind, method, invariants, assurance)
        { kind: kind, method: method, invariants: invariants.map { |clause| clause[:text] }, assurance: assurance }
      end

      def lower_fields(text) = text.gsub(/@([a-z_]\w*)/, '\\1')

      def state_post(clause, expression, fields, source_text: clause[:text])
        origin = {
          source_text: source_text,
          source_line: clause[:line],
          source_digest: Digest::SHA256.hexdigest(source_text.to_s),
          normalized_digest: Digest::SHA256.hexdigest(expression.to_s),
          source_vacuous: state_source_vacuous?(source_text, fields)
        }
        clause.merge(kind: 'ensures', text: expression, state_origin: origin)
      end

      def state_source_vacuous?(text, fields)
        source_text = text.to_s
        used_names = source_text.scan(/[a-zA-Z_]\w*/).to_set
        fresh_name = lambda do |label|
          stem = "__rubyvow_state_source_#{label.gsub(/[^a-zA-Z0-9_]/, '_')}"
          candidate = stem
          suffix = 0
          while used_names.include?(candidate)
            suffix += 1
            candidate = "#{stem}_#{suffix}"
          end
          used_names << candidate
          candidate
        end
        current_names = fields.to_h { |field| [field, fresh_name.call("current_#{field.delete_prefix('@')}")] }
        old_names = fields.to_h { |field| [field, fresh_name.call("old_#{field.delete_prefix('@')}")] }
        normalized = source_text.gsub(/old\((@[a-z_]\w*)\)/) do
          field = Regexp.last_match(1)
          raise UnsupportedStateSyntax, "Unknown state field #{field}" unless fields.include?(field)
          old_names.fetch(field)
        end.gsub(/@[a-z_]\w*/) do |field|
          raise UnsupportedStateSyntax, "Unknown state field #{field}" unless fields.include?(field)
          current_names.fetch(field)
        end
        expression_always_true?(IR::Expression.new(normalized).tree) == true
      rescue IR::ParseError
        # Unsupported source predicates do not earn a state translation
        # exception to the regular checker’s vacuity safeguard.
        true
      end

      def expression_always_true?(node)
        case node[0]
        when :var
          node[1] == 'true' ? true : node[1] == 'false' ? false : nil
        when :unary
          return nil unless node[1] == '!'
          value = expression_always_true?(node[2])
          value.nil? ? nil : !value
        when :binary
          operator, left, right = node[1], node[2], node[3]
          if %w[== <= >=].include?(operator) && left == right
            true
          elsif %w[!= < >].include?(operator) && left == right
            false
          elsif operator == '&&'
            left_value = expression_always_true?(left)
            right_value = expression_always_true?(right)
            left_value == false || right_value == false ? false :
              left_value == true && right_value == true ? true : nil
          elsif operator == '||'
            left_value = expression_always_true?(left)
            right_value = expression_always_true?(right)
            left_value == true || right_value == true ? true :
              left_value == false && right_value == false ? false : nil
          else
            nil
          end
        when :if
          condition = expression_always_true?(node[1])
          yes_value = expression_always_true?(node[2])
          no_value = expression_always_true?(node[3])
          condition.nil? ? (yes_value == no_value ? yes_value : nil) : (condition ? yes_value : no_value)
        else
          nil
        end
      end

      def state_mutation_counterexample(assignments, fields, method_params, pre_clauses)
        pre = IR::Expression.new(pre_clauses.map { |clause| "(#{clause[:text]})" }.join(' && '))
        updates = assignments.transform_values { |rhs| IR::Expression.new(lower_fields(rhs)) }
        names = fields.map { |field| field.delete_prefix('@') } + method_params.map { |param| param[:name] }
        values = (-10..10).to_a
        walk = lambda do |index, env|
          if index == names.length
            return nil unless pre.evaluate(env) == true
            changed = fields.filter_map do |field|
              key = field.delete_prefix('@')
              value = updates[field]&.evaluate(env) || env.fetch(key)
              { field: field, entry: env.fetch(key), exit: value } if value != env.fetch(key)
            end
            return changed.empty? ? nil : { entry: env, changed_fields: changed }
          end
          values.each do |value|
            found = walk.call(index + 1, env.merge(names[index] => value))
            return found if found
          end
          nil
        end
        walk.call(0, {})
      end

      def error(code, message)
        { status: 'ERROR', obligations: [], errors: [{ code: code, message: message }] }
      end
    end
  end
end
