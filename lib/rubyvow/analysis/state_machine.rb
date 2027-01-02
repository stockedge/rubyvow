# frozen_string_literal: true

require 'prism'

module RubyVow
  module Analysis
    # Parses the declaration-only RV20 state-machine subset into a finite model.
    # Transition execution and Quint exploration remain separate obligations.
    module StateMachine
      HEADER = /\Amachine\s+([A-Z]\w*)\s*\z/
      STATE_NAME = /\A[A-Z]\w*\z/
      VIA_TARGET = /\A[A-Z]\w*(?:::[A-Z]\w*)*[.#][a-z_]\w*[!?=]?\z/
      module_function

      def parse(source, errors: [])
        lines = source.to_s.lines
        machines = []
        names = {}
        index = 0
        while index < lines.length
          raw = lines[index]
          header = raw.chomp.match(HEADER)
          unless header
            index += 1
            next
          end
          start_line = index + 1
          name = header[1]
          duplicate = names.key?(name)
          if duplicate
            error(errors, 'STATE_MACHINE_DUPLICATE', "Duplicate machine #{name}", start_line)
          else
            names[name] = true
          end
          index += 1
          body = []
          while index < lines.length && lines[index].strip != 'end'
            body << [lines[index].strip, index + 1]
            index += 1
          end
          unless index < lines.length
            error(errors, 'STATE_MACHINE_UNCLOSED', "Machine #{name} has no closing end", start_line)
            break
          end
          machine, machine_errors = parse_body(name, body, start_line)
          errors.concat(machine_errors)
          machines << machine if machine && machine_errors.empty? && !duplicate
          index += 1
        end
        machines
      end

      def parse_body(name, body, start_line)
        errors = []
        state_rows = []
        initial_rows = []
        transitions = []
        invariants = []
        body.each do |line, line_number|
          next if line.empty? || line.start_with?('#')
          case line
          when /\Astates\s+(.+)\z/
            state_rows << [Regexp.last_match(1), line_number]
          when /\Ainitial\s+([A-Z]\w*)\s*\z/
            initial_rows << [Regexp.last_match(1), line_number]
          when /\Atransition\s+([a-z_]\w*)\s+from\s+(.+?)\s+to\s+([A-Z]\w*)\s+via\s+([^\s]+)(?:\s+when\s+(.+))?\z/
            event, from_text, target, via, guard = Regexp.last_match.captures
            from = from_text.split(',').map(&:strip)
            if from.empty? || from.any? { |item| !item.match?(STATE_NAME) } || !via.match?(VIA_TARGET) || (guard && guard.strip.empty?)
              error(errors, 'STATE_MACHINE_TRANSITION_INVALID', 'Transition source, via target, or guard is malformed', line_number)
            else
              transitions << { event: event, from: from, to: target, via: via, guard: guard&.strip, line: line_number }
            end
          when /\Ainvariant\s+(.+)\z/
            invariants << { expression: Regexp.last_match(1).strip, line: line_number }
          else
            error(errors, 'STATE_MACHINE_CLAUSE_UNSUPPORTED', "Unsupported machine clause #{line.inspect}", line_number)
          end
        end
        if state_rows.length != 1
          error(errors, 'STATE_MACHINE_STATES', 'A machine must declare exactly one states clause', state_rows[1]&.last || start_line)
        end
        if initial_rows.length != 1
          error(errors, 'STATE_MACHINE_INITIAL', 'A machine must declare exactly one initial state', initial_rows[1]&.last || start_line)
        end
        states = state_rows.first ? state_rows.first.first.split(',').map(&:strip) : []
        if states.empty? || states.any? { |state| !state.match?(STATE_NAME) } || states.uniq.length != states.length
          error(errors, 'STATE_MACHINE_STATES', 'State names must be nonempty, unique constants', state_rows.first&.last || start_line)
        end
        initial = initial_rows.first&.first
        if initial && !states.include?(initial)
          error(errors, 'STATE_MACHINE_INITIAL_UNKNOWN', "Initial state #{initial} is not declared", initial_rows.first.last)
        end
        if transitions.empty?
          error(errors, 'STATE_MACHINE_TRANSITIONS', 'A machine must declare at least one transition', start_line)
        end
        duplicate_events = transitions.group_by { |item| item.fetch(:event) }.select { |_event, items| items.length > 1 }
        duplicate_events.each_value do |items|
          error(errors, 'STATE_MACHINE_EVENT_DUPLICATE', "Transition event #{items.first.fetch(:event)} is declared more than once", items.last.fetch(:line))
        end
        transitions.each do |transition|
          unknown = (transition.fetch(:from) + [transition.fetch(:to)]) - states
          unless unknown.empty?
            error(errors, 'STATE_MACHINE_TRANSITION_STATE_UNKNOWN', "Transition references undeclared state(s): #{unknown.uniq.join(', ')}", transition.fetch(:line))
          end
          if transition.fetch(:from).uniq.length != transition.fetch(:from).length
            error(errors, 'STATE_MACHINE_TRANSITION_SOURCE_DUPLICATE', 'Transition source states must be unique', transition.fetch(:line))
          end
        end
        return [nil, errors] unless errors.empty?
        [{ name: name, states: states, initial: initial, transitions: transitions.map { |item| item.reject { |key, _| key == :line } },
           invariants: invariants.map { |item| item.fetch(:expression) }, source_line: start_line }, errors]
      end
      private_class_method :parse_body

      def validate_via_mapping(machine, ruby_source)
        parsed = Prism.parse(ruby_source.to_s)
        unless parsed.success?
          return { status: 'UNKNOWN', errors: [{ code: 'STATE_MACHINE_VIA_SOURCE_INVALID',
            message: parsed.errors.first.message }] }
        end
        targets = []
        walk = lambda do |node, namespace|
          case node
          when Prism::ClassNode, Prism::ModuleNode
            path = node.constant_path&.full_name
            nested = [namespace, path].compact.reject(&:empty?).join('::')
            node.body&.compact_child_nodes&.each { |child| walk.call(child, nested) }
          when Prism::DefNode
            if node.receiver.nil? && !namespace.empty?
              targets << "#{namespace}##{node.name}"
            elsif node.receiver.is_a?(Prism::SelfNode) && !namespace.empty?
              targets << "#{namespace}.#{node.name}"
            end
          else
            node.compact_child_nodes.each { |child| walk.call(child, namespace) }
          end
        end
        parsed.value.compact_child_nodes.each { |node| walk.call(node, '') }
        transitions = machine.fetch(:transitions)
        missing = transitions.reject { |transition| targets.include?(transition.fetch(:via)) }
        return { status: 'UNKNOWN', errors: [{ code: 'STATE_MACHINE_VIA_MAPPING_MISSING',
          message: "via targets are not defined in Ruby source: #{missing.map { |item| item.fetch(:via) }.uniq.join(', ')}" }] } unless missing.empty?
        { status: 'PASS', mappings: transitions.map { |item| { event: item.fetch(:event), from: item.fetch(:from),
          to: item.fetch(:to), via: item.fetch(:via) } } }
      rescue StandardError => error
        { status: 'UNKNOWN', errors: [{ code: 'STATE_MACHINE_VIA_MAPPING_INVALID', message: error.message }] }
      end

      def quint_source(machine, initial:, event:, ruby_source:)
        mapping = validate_via_mapping(machine, ruby_source)
        raise ArgumentError, mapping.fetch(:errors).map { |item| item.fetch(:code) }.join(', ') unless mapping.fetch(:status) == 'PASS'
        states = machine.fetch(:states)
        transitions = machine.fetch(:transitions)
        raise ArgumentError, 'STATE_MACHINE_GUARD_UNSUPPORTED' if transitions.any? { |item| item[:guard] }
        raise ArgumentError, 'STATE_MACHINE_EVENT_UNKNOWN' unless transitions.any? { |item| item.fetch(:event) == event }
        raise ArgumentError, 'STATE_MACHINE_INITIAL_UNKNOWN' unless states.include?(initial)
        invariants = machine.fetch(:invariants).each_with_index.map do |expression, index|
          "val rv_invariant_#{index} = #{quint_invariant(expression, states)}"
        end
        seen_names = states.each_index.map { |index| "visited_#{index}" }
        seen_declarations = seen_names.each_with_index.map { |name, _index| "var #{name}: bool" }
        init_values = states.each_with_index.map { |_state, index| "#{seen_names[index]}' = #{states[index] == initial}" }
        matching = transitions.find { |item| item.fetch(:event) == event }
        branches = matching.fetch(:from).map do |from|
          updates = ["state' = #{matching.fetch(:to)}"] + states.each_with_index.map do |state, index|
            "#{seen_names[index]}' = #{state == matching.fetch(:to) ? 'true' : seen_names[index]}"
          end
          "if (state == #{from}) { all { #{updates.join(', ')} } }"
        end
        hold = ( ["state' = state"] + seen_names.map { |name| "#{name}' = #{name}" } ).join(', ')
        step = branches.reduce("all { #{hold} }") { |otherwise, branch| "#{branch} else #{otherwise}" }
        <<~QNT
          module #{quint_module_name(machine.fetch(:name))} {
            type State = #{states.join(' | ')}
            type Event = #{transitions.map { |item| item.fetch(:event) }.uniq.join(' | ')}
            val operation = #{event}
            var state: State
            #{seen_declarations.join("\n  ")}
            #{invariants.join("\n  ")}
            action init = all { state' = #{initial}, #{init_values.join(', ')} }
            action step = #{step}
          }
        QNT
      end

      def quint_invariant(expression, states)
        converted = expression.gsub(/visited\(([A-Z]\w*)\)/) do
          state = Regexp.last_match(1)
          index = states.index(state) or raise ArgumentError, 'STATE_MACHINE_INVARIANT_STATE_UNKNOWN'
          "visited_#{index}"
        end.gsub('&&', ' and ').gsub('||', ' or ').gsub(/!\s*(visited_\d+|true|false)\b/, 'not(\\1)')
        allowed = converted.gsub(/\b(?:visited_\d+|true|false|and|or|not)\b/, '').gsub(/[\s()]/, '')
        raise ArgumentError, 'STATE_MACHINE_INVARIANT_UNSUPPORTED' unless allowed.empty?
        converted
      end
      private_class_method :quint_invariant

      def quint_module_name(name)
        name.gsub(/([a-z0-9])([A-Z])/, '\\1_\\2').downcase
      end
      private_class_method :quint_module_name

      def error(errors, code, message, line)
        errors << { code: code, message: message, line: line, column: 0 }
      end
      private_class_method :error
    end
  end
end
