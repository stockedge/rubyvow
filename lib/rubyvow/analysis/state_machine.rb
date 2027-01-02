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
      INPUT_NAME = /\A[a-z_]\w*\z/
      MAX_PROJECTION_CONFIGURATIONS = 4096
      MAX_PROJECTION_CELLS = 100_000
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
        input_rows = []
        transitions = []
        invariants = []
        body.each do |line, line_number|
          next if line.empty? || line.start_with?('#')
          case line
          when /\Astates\s+(.+)\z/
            state_rows << [Regexp.last_match(1), line_number]
          when /\Ainitial\s+([A-Z]\w*)\s*\z/
            initial_rows << [Regexp.last_match(1), line_number]
          when /\Ainputs\s+(.+)\z/
            input_rows << [Regexp.last_match(1), line_number]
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
        if input_rows.length > 1
          error(errors, 'STATE_MACHINE_INPUTS', 'A machine may declare inputs only once', input_rows[1].last)
        end
        inputs = input_rows.empty? ? {} : parse_inputs(input_rows.first.first, input_rows.first.last, errors)
        transitions.each do |transition|
          if %w[unknown_event init step true false and or not state operation].include?(transition.fetch(:event))
            error(errors, 'STATE_MACHINE_EVENT_RESERVED', "Transition event name is reserved: #{transition.fetch(:event)}", transition.fetch(:line))
          end
        end
        if states.any? { |state| %w[State Event].include?(state) }
          error(errors, 'STATE_MACHINE_STATE_RESERVED', 'State names State and Event are reserved by the Quint lowering', state_rows.first&.last || start_line)
        end
        reserved_inputs = %w[state operation init step true false and or not module import export def pure action run temporal nondet invariant observation assume const val var]
        input_collision = inputs.keys.find { |input| reserved_inputs.include?(input) || input.match?(/\Avisited_\d+\z/) }
        if input_collision
          error(errors, 'STATE_MACHINE_INPUT_RESERVED', "Input name is reserved by the Quint lowering: #{input_collision}", input_rows.first&.last || start_line)
        end
        event_input_collision = inputs.keys & transitions.map { |item| item.fetch(:event) }
        unless event_input_collision.empty?
          error(errors, 'STATE_MACHINE_INPUT_EVENT_COLLISION', "Input name collides with an event: #{event_input_collision.join(', ')}", input_rows.first&.last || start_line)
        end
        duplicate_events = transitions.group_by { |item| item.fetch(:event) }.select { |_event, items| items.length > 1 }
        duplicate_events.each_value do |items|
          error(errors, 'STATE_MACHINE_EVENT_DUPLICATE', "Transition event #{items.first.fetch(:event)} is declared more than once", items.last.fetch(:line))
        end
        transitions.each do |transition|
          if transition[:guard]
            begin
              parse_guard(transition.fetch(:guard), inputs)
            rescue ArgumentError => guard_error
              code = guard_error.message.split(':', 2).first
              error(errors, code, "Unsupported or ill-typed transition guard: #{transition.fetch(:guard)}", transition.fetch(:line))
            end
          end
          unknown = (transition.fetch(:from) + [transition.fetch(:to)]) - states
          unless unknown.empty?
            error(errors, 'STATE_MACHINE_TRANSITION_STATE_UNKNOWN', "Transition references undeclared state(s): #{unknown.uniq.join(', ')}", transition.fetch(:line))
          end
          if transition.fetch(:from).uniq.length != transition.fetch(:from).length
            error(errors, 'STATE_MACHINE_TRANSITION_SOURCE_DUPLICATE', 'Transition source states must be unique', transition.fetch(:line))
          end
        end
        return [nil, errors] unless errors.empty?
        [{ name: name, states: states, initial: initial, inputs: inputs,
           transitions: transitions.map { |item| item.reject { |key, _| key == :line } },
           invariants: invariants.map { |item| item.fetch(:expression) }, source_line: start_line }, errors]
      end
      private_class_method :parse_body

      def parse_inputs(text, line, errors)
        result = {}
        text.split(',').each do |entry|
          match = entry.strip.match(/\A([a-z_]\w*)\s*:\s*(Bool|Integer\[(-?\d+)\.\.(-?\d+)\])\z/)
          unless match
            error(errors, 'STATE_MACHINE_INPUT_TYPE_UNSUPPORTED', "Input must be Bool or a bounded Integer domain: #{entry.strip.inspect}", line)
            next
          end
          name, type, minimum, maximum = match.captures
          if result.key?(name) || %w[true false and or not].include?(name)
            error(errors, 'STATE_MACHINE_INPUT_DUPLICATE', "Input name is duplicated or reserved: #{name}", line)
            next
          end
          if type == 'Bool'
            result[name] = { type: 'Bool', values: [false, true] }
          else
            min = Integer(minimum, 10); max = Integer(maximum, 10)
            if max < min || max - min > 16
              error(errors, 'STATE_MACHINE_INPUT_RANGE_INVALID', "Input #{name} needs a finite Integer range of at most 17 values", line)
              next
            end
            result[name] = { type: 'Integer', minimum: min, maximum: max }
          end
        end
        result
      end
      private_class_method :parse_inputs

      def validate_via_mapping(machine, ruby_source)
        parsed = Prism.parse(ruby_source.to_s)
        unless parsed.success?
          return { status: 'UNKNOWN', errors: [{ code: 'STATE_MACHINE_VIA_SOURCE_INVALID',
            message: parsed.errors.first.message }] }
        end
        targets = {}
        walk = lambda do |node, namespace|
          case node
          when Prism::ClassNode, Prism::ModuleNode
            path = node.constant_path&.full_name
            nested = [namespace, path].compact.reject(&:empty?).join('::')
            node.body&.compact_child_nodes&.each { |child| walk.call(child, nested) }
          when Prism::DefNode
            parameters = node.parameters ? (node.parameters.requireds + node.parameters.optionals + node.parameters.keywords).filter_map do |parameter|
              parameter.respond_to?(:name) ? parameter.name.to_s : nil
            end : []
            if node.receiver.nil? && !namespace.empty?
              targets["#{namespace}##{node.name}"] = parameters
            elsif node.receiver.is_a?(Prism::SelfNode) && !namespace.empty?
              targets["#{namespace}.#{node.name}"] = parameters
            end
          else
            node.compact_child_nodes.each { |child| walk.call(child, namespace) }
          end
        end
        parsed.value.compact_child_nodes.each { |node| walk.call(node, '') }
        transitions = machine.fetch(:transitions)
        missing = transitions.reject { |transition| targets.key?(transition.fetch(:via)) }
        return { status: 'UNKNOWN', errors: [{ code: 'STATE_MACHINE_VIA_MAPPING_MISSING',
          message: "via targets are not defined in Ruby source: #{missing.map { |item| item.fetch(:via) }.uniq.join(', ')}" }] } unless missing.empty?
        missing_inputs = transitions.select do |transition|
          transition[:guard] && (guard_input_names(transition.fetch(:guard), machine.fetch(:inputs, {})) - targets.fetch(transition.fetch(:via))).any?
        end
        unless missing_inputs.empty?
          return { status: 'UNKNOWN', errors: [{ code: 'STATE_MACHINE_VIA_INPUT_MAPPING_MISSING',
            message: "guard inputs are not accepted by via target(s): #{missing_inputs.map { |item| item.fetch(:via) }.uniq.join(', ')}" }] }
        end
        { status: 'PASS', mappings: transitions.map { |item| { event: item.fetch(:event), from: item.fetch(:from),
          to: item.fetch(:to), via: item.fetch(:via), guard_inputs: item[:guard] ? guard_input_names(item.fetch(:guard), machine.fetch(:inputs, {})) : [] } } }
      rescue StandardError => error
        { status: 'UNKNOWN', errors: [{ code: 'STATE_MACHINE_VIA_MAPPING_INVALID', message: error.message }] }
      end

      def quint_source(machine, initial:, event:, ruby_source:, inputs: {})
        mapping = validate_via_mapping(machine, ruby_source)
        raise ArgumentError, mapping.fetch(:errors).map { |item| item.fetch(:code) }.join(', ') unless mapping.fetch(:status) == 'PASS'
        states = machine.fetch(:states)
        transitions = machine.fetch(:transitions)
        domains = machine.fetch(:inputs, {})
        declared_events = transitions.map { |item| item.fetch(:event) }.uniq
        quint_event = event.is_a?(String) && declared_events.include?(event) ? event : 'unknown_event'
        raise ArgumentError, 'STATE_MACHINE_INITIAL_UNKNOWN' unless states.include?(initial)
        supplied_inputs = normalize_inputs(domains, inputs: inputs)
        input_declarations = domains.map do |name, declaration|
          quint_type = declaration.fetch(:type) == 'Bool' ? 'bool' : 'int'
          "val #{name}: #{quint_type} = #{quint_value(supplied_inputs.fetch(name))}"
        end
        parsed_guards = transitions.to_h do |item|
          [item.fetch(:event), item[:guard] && parse_guard(item.fetch(:guard), domains)]
        end
        invariants = machine.fetch(:invariants).each_with_index.map do |expression, index|
          "val rv_invariant_#{index} = #{quint_invariant(expression, states, domains)}"
        end
        seen_names = states.each_index.map { |index| "visited_#{index}" }
        seen_declarations = seen_names.each_with_index.map { |name, _index| "var #{name}: bool" }
        init_values = states.each_with_index.map { |_state, index| "#{seen_names[index]}' = #{states[index] == initial}" }
        matching = transitions.find { |item| item.fetch(:event) == quint_event }
        branches = matching ? matching.fetch(:from).map do |from|
          guard = parsed_guards.fetch(quint_event)
          condition = "state == #{from}"
          condition += " and (#{guard_to_quint(guard)})" if guard
          updates = ["state' = #{matching.fetch(:to)}"] + states.each_with_index.map do |state, index|
            "#{seen_names[index]}' = #{state == matching.fetch(:to) ? 'true' : seen_names[index]}"
          end
          "if (#{condition}) { all { #{updates.join(', ')} } }"
        end : []
        hold = ( ["state' = state"] + seen_names.map { |name| "#{name}' = #{name}" } ).join(', ')
        step = branches.reduce("all { #{hold} }") { |otherwise, branch| "#{branch} else #{otherwise}" }
        <<~QNT
          module #{quint_module_name(machine.fetch(:name))} {
            type State = #{states.join(' | ')}
            type Event = #{(transitions.map { |item| item.fetch(:event) }.uniq + ['unknown_event']).join(' | ')}
            val operation: Event = #{quint_event}
            #{input_declarations.join("\n  ")}
            var state: State
            #{seen_declarations.join("\n  ")}
            #{invariants.join("\n  ")}
            action init = all { state' = #{initial}, #{init_values.join(', ')} }
            action step = #{step}
          }
        QNT
      end

      def project(machine, state:, event:, inputs: {})
        domains = machine.fetch(:inputs, {})
        values = normalize_inputs(domains, inputs: inputs)
        return { status: 'REFUSED', accepted: false, state: state, reason: 'UNKNOWN_STATE' } unless machine.fetch(:states).include?(state)
        transition = machine.fetch(:transitions).find { |item| item.fetch(:event) == event }
        return { status: 'REFUSED', accepted: false, state: state, reason: 'UNKNOWN_EVENT' } unless transition
        return { status: 'REFUSED', accepted: false, state: state, reason: 'TRANSITION_DISABLED' } unless transition.fetch(:from).include?(state)
        if transition[:guard] && !guard_value(parse_guard(transition.fetch(:guard), domains), values)
          return { status: 'REFUSED', accepted: false, state: state, reason: 'GUARD_FALSE' }
        end
        { status: 'ACCEPTED', accepted: true, state: transition.fetch(:to), event: event }
      rescue ArgumentError => error
        { status: 'UNKNOWN', accepted: nil, state: state, reason: error.message }
      end

      # Compare the finite state-machine projection against an explicitly
      # supplied Ruby behavior callback. The callback is invoked only when the
      # caller requests this replay; its result is checked as data and never
      # promoted to a proof beyond the enumerated finite domain.
      def compare_ruby_projection(machine, ruby_projector:)
        unless ruby_projector.respond_to?(:call)
          return { status: 'UNKNOWN', errors: [{ code: 'STATE_MACHINE_RUBY_PROJECTOR_REQUIRED' }] }
        end
        states = machine.fetch(:states)
        domains = machine.fetch(:inputs, {})
        events = machine.fetch(:transitions).map { |item| item.fetch(:event) }.uniq + ['unknown_event']
        vectors = input_vectors(domains)
        configuration_bound = states.length * (2**states.length)
        cell_bound = configuration_bound * events.length * vectors.length
        if configuration_bound > MAX_PROJECTION_CONFIGURATIONS || cell_bound > MAX_PROJECTION_CELLS
          return { status: 'UNKNOWN', scope: 'bounded reachable state/history projection', complete: false,
            errors: [{ code: 'STATE_MACHINE_PROJECTION_BOUND_EXCEEDED' }], bounds: {
              reachable_configurations: MAX_PROJECTION_CONFIGURATIONS, projection_cells: MAX_PROJECTION_CELLS,
              requested_reachable_configurations: configuration_bound, requested_projection_cells: cell_bound
            } }
        end

        initial = machine.fetch(:initial)
        queue = [[initial, [initial], []]]
        visited = { [initial, [initial].sort] => true }
        checks = 0
        until queue.empty?
          state, history, path = queue.shift
          events.each do |event|
            vectors.each do |inputs|
              expected = project(machine, state: state, event: event, inputs: inputs)
              transition = machine.fetch(:transitions).find { |item| item.fetch(:event) == event }
              begin
                actual = ruby_projector.call(state: state, event: event, inputs: inputs.dup.freeze,
                  history: history.dup.freeze, via: transition && transition.fetch(:via))
              rescue StandardError => error
                return { status: 'UNKNOWN', scope: 'bounded reachable state/history projection', complete: false,
                  reason_codes: ['STATE_MACHINE_RUBY_PROJECTION_ERROR'], error_class: error.class.name,
                  counterexample: { trace: path, state: state, event: event, inputs: inputs } }
              end
              unless actual.is_a?(Hash) && (actual[:accepted] == true || actual[:accepted] == false) &&
                  states.include?(actual[:state] || actual['state'])
                return { status: 'UNKNOWN', scope: 'bounded reachable state/history projection', complete: false,
                  reason_codes: ['STATE_MACHINE_RUBY_PROJECTION_SHAPE_INVALID'],
                  counterexample: { trace: path, state: state, event: event, inputs: inputs } }
              end
              actual_accepted = actual.key?(:accepted) ? actual[:accepted] : actual['accepted']
              actual_state = actual.key?(:state) ? actual[:state] : actual['state']
              checks += 1
              expected_accepted = expected.fetch(:accepted)
              expected_state = expected.fetch(:state)
              unless actual_accepted == expected_accepted && actual_state == expected_state
                mismatch_step = { state: state, event: event, inputs: inputs,
                  model: { accepted: expected_accepted, state: expected_state },
                  ruby: { accepted: actual_accepted, state: actual_state } }
                return { status: 'REFUTED', scope: 'bounded reachable state/history projection', complete: true,
                  shortest_counterexample: true, trace: path + [mismatch_step], counterexample: mismatch_step,
                  checked_before_mismatch: checks - 1, reachable_configurations_checked: visited.length,
                  model_to_ruby: 'REFUTED', ruby_to_model: 'REFUTED', fairness: 'none' }
              end
              next_history = expected_accepted ? (history.include?(expected_state) ? history : history + [expected_state]) : history
              next_state = expected_state
              key = [next_state, next_history.sort]
              next if visited.key?(key)
              visited[key] = true
              queue << [next_state, next_history, path + [{ state: state, event: event, inputs: inputs,
                accepted: expected_accepted, next_state: next_state }]]
              if visited.length > MAX_PROJECTION_CONFIGURATIONS
                return { status: 'UNKNOWN', scope: 'bounded reachable state/history projection', complete: false,
                  reason_codes: ['STATE_MACHINE_PROJECTION_CONFIGURATION_LIMIT'],
                  reachable_configurations_checked: visited.length }
              end
            end
          end
        end
        { status: 'PASS', scope: 'bounded reachable state/history projection', complete: true,
          shortest_counterexample: nil, reachable_configurations_checked: visited.length,
          projection_cells_checked: checks, model_to_ruby: 'PASS', ruby_to_model: 'PASS',
          bounds: { reachable_configurations: MAX_PROJECTION_CONFIGURATIONS, projection_cells: MAX_PROJECTION_CELLS,
            event_choices: events.length, input_assignments_per_event: vectors.length }, fairness: 'none' }
      rescue StandardError => error
        { status: 'UNKNOWN', scope: 'bounded reachable state/history projection', complete: false,
          reason_codes: ['STATE_MACHINE_PROJECTION_INVALID'], error_class: error.class.name }
      end

      # Generate an exhaustive finite Quint step relation. Each step chooses an
      # event and one value from every declared finite input domain; state and
      # visited flags are updated from that same choice.
      def quint_model(machine, ruby_source:)
        mapping = validate_via_mapping(machine, ruby_source)
        raise ArgumentError, mapping.fetch(:errors).map { |item| item.fetch(:code) }.join(', ') unless mapping.fetch(:status) == 'PASS'
        states = machine.fetch(:states)
        transitions = machine.fetch(:transitions)
        domains = machine.fetch(:inputs, {})
        vectors = input_vectors(domains)
        events = transitions.map { |item| item.fetch(:event) }.uniq + ['unknown_event']
        input_declarations = domains.map do |name, declaration|
          type = declaration.fetch(:type) == 'Bool' ? 'bool' : 'int'
          "var #{name}: #{type}"
        end
        branches = events.product(vectors).map do |event, values|
          transition = transitions.find { |item| item.fetch(:event) == event }
          active = transition && (!transition[:guard] || guard_value(parse_guard(transition.fetch(:guard), domains), values))
          from = active ? transition.fetch(:from) : []
          condition = from.map { |state| "state == #{state}" }.join(' or ')
          state_next = from.empty? ? 'state' : "if (#{condition}) { #{transition.fetch(:to)} } else { state }"
          visited_next = "visited.union(Set(#{state_next}))"
          assignments = ["operation' = #{event}"] + domains.map { |name, _declaration| "#{name}' = #{quint_value(values.fetch(name))}" } +
            ["state' = #{state_next}", "visited' = #{visited_next}"]
          "all { #{assignments.join(', ')} }"
        end
        default_event = events.first
        default_inputs = vectors.first
        init = ["operation' = #{default_event}"] + domains.map { |name, _declaration| "#{name}' = #{quint_value(default_inputs.fetch(name))}" } +
          ["state' = #{machine.fetch(:initial)}", "visited' = Set(#{machine.fetch(:initial)})"]
        invariants = machine.fetch(:invariants).each_with_index.map do |expression, index|
          rendered = quint_invariant(expression, states, domains).gsub(/visited_(\d+)/) { "visited.contains(#{states.fetch(Regexp.last_match(1).to_i)})" }
          "val rv_invariant_#{index} = #{rendered}"
        end
        <<~QNT
          module #{quint_module_name(machine.fetch(:name))} {
            type State = #{states.join(' | ')}
            type Event = #{events.join(' | ')}
            var operation: Event
            #{input_declarations.join("\n  ")}
            var state: State
            var visited: Set[State]
            #{invariants.join("\n  ")}
            action init = all { #{init.join(', ')} }
            action step = any { #{branches.join(",\n    ")} }
          }
        QNT
      end

      def model_metadata(machine, seed:, depth:)
        raise ArgumentError, 'STATE_MACHINE_DEPTH_INVALID' unless depth.is_a?(Integer) && depth.positive?
        domains = machine.fetch(:inputs, {})
        vectors = input_vectors(domains)
        { backend: 'quint', seed: seed.to_s, depth: depth, input_assignments_per_step: vectors.length,
          event_choices_per_step: machine.fetch(:transitions).map { |item| item.fetch(:event) }.uniq.length + 1,
          explored_transition_choices_per_step: vectors.length * (machine.fetch(:transitions).map { |item| item.fetch(:event) }.uniq.length + 1),
          visited_history: true, fairness: 'none', bounded: true }
      end

      def input_vectors(domains)
        names = domains.keys
        values = domains.map do |_name, domain|
          domain.fetch(:type) == 'Bool' ? [false, true] : (domain.fetch(:minimum)..domain.fetch(:maximum)).to_a
        end
        total = values.reduce(1) { |count, choices| count * choices.length }
        raise ArgumentError, 'STATE_MACHINE_INPUT_DOMAIN_TOO_LARGE' if total > 256
        names.empty? ? [{}] : values.shift.product(*values).map { |row| names.zip(Array(row)).to_h }
      end
      private_class_method :input_vectors

      def normalize_inputs(domains, inputs:)
        raise ArgumentError, 'STATE_MACHINE_INPUTS_REQUIRED' unless inputs.is_a?(Hash)
        raise ArgumentError, 'STATE_MACHINE_INPUT_BINDING_INVALID' unless inputs.keys.all? { |key| key.is_a?(String) || key.is_a?(Symbol) } &&
          inputs.keys.map(&:to_s).uniq.length == inputs.length
        normalized = inputs.to_h { |key, value| [key.to_s, value] }
        raise ArgumentError, 'STATE_MACHINE_INPUT_BINDING_INVALID' unless normalized.keys.sort == domains.keys.sort
        domains.each do |name, declaration|
          value = normalized.fetch(name)
          valid = if declaration.fetch(:type) == 'Bool'
                    value.equal?(true) || value.equal?(false)
                  else
                    value.is_a?(Integer) && value.between?(declaration.fetch(:minimum), declaration.fetch(:maximum))
                  end
          raise ArgumentError, "STATE_MACHINE_INPUT_VALUE_INVALID:#{name}" unless valid
        end
        normalized
      end
      private_class_method :normalize_inputs

      def parse_guard(expression, domains)
        GuardParser.new(expression, domains).parse
      end
      private_class_method :parse_guard

      def guard_input_names(expression, domains = {})
        collect_inputs(parse_guard(expression, domains))
      end
      private_class_method :guard_input_names

      def collect_inputs(node, result = [])
        return result if !node.is_a?(Array)
        result << node.fetch(1) if node.first == :input
        node.drop(1).each { |child| collect_inputs(child, result) }
        result.uniq
      end
      private_class_method :collect_inputs

      def guard_value(node, inputs)
        return node.fetch(1) if node.first == :literal
        return inputs.fetch(node.fetch(1)) if node.first == :input
        case node.first
        when :not then !guard_value(node.fetch(1), inputs)
        when :and then guard_value(node.fetch(1), inputs) && guard_value(node.fetch(2), inputs)
        when :or then guard_value(node.fetch(1), inputs) || guard_value(node.fetch(2), inputs)
        when :eq then guard_value(node.fetch(1), inputs) == guard_value(node.fetch(2), inputs)
        when :neq then guard_value(node.fetch(1), inputs) != guard_value(node.fetch(2), inputs)
        when :lt then guard_value(node.fetch(1), inputs) < guard_value(node.fetch(2), inputs)
        when :lte then guard_value(node.fetch(1), inputs) <= guard_value(node.fetch(2), inputs)
        when :gt then guard_value(node.fetch(1), inputs) > guard_value(node.fetch(2), inputs)
        when :gte then guard_value(node.fetch(1), inputs) >= guard_value(node.fetch(2), inputs)
        else raise ArgumentError, 'STATE_MACHINE_GUARD_UNSUPPORTED'
        end
      end
      private_class_method :guard_value

      def guard_to_quint(node)
        return quint_value(node.fetch(1)) if node.first == :literal
        return node.fetch(1) if node.first == :input
        left = guard_to_quint(node.fetch(1))
        return "not(#{left})" if node.first == :not
        right = guard_to_quint(node.fetch(2))
        operator = { and: 'and', or: 'or', eq: '==', neq: '!=', lt: '<', lte: '<=', gt: '>', gte: '>=' }.fetch(node.first)
        "(#{left} #{operator} #{right})"
      end
      private_class_method :guard_to_quint

      def quint_value(value)
        value == true ? 'true' : (value == false ? 'false' : Integer(value).to_s)
      end
      private_class_method :quint_value

      class GuardParser
        TOKEN = /\G\s*(&&|\|\||==|!=|<=|>=|[!()<>]|[a-z_]\w*|-?\d+)/

        def initialize(source, domains)
          @source = source.to_s
          @domains = domains
          @tokens = []
          offset = 0
          while offset < @source.length
            break if @source[offset..].strip.empty?
            match = TOKEN.match(@source, offset)
            raise ArgumentError, 'STATE_MACHINE_GUARD_UNSUPPORTED' unless match
            @tokens << match[1]
            offset = match.end(0)
          end
          @index = 0
        end

        def parse
          tree = parse_or
          raise ArgumentError, 'STATE_MACHINE_GUARD_UNSUPPORTED' unless @index == @tokens.length && infer(tree) == 'Bool'
          tree
        end

        private

        def parse_or
          left = parse_and
          while accept('||')
            right = parse_and
            require_type(left, 'Bool'); require_type(right, 'Bool')
            left = [:or, left, right]
          end
          left
        end

        def parse_and
          left = parse_compare
          while accept('&&')
            right = parse_compare
            require_type(left, 'Bool'); require_type(right, 'Bool')
            left = [:and, left, right]
          end
          left
        end

        def parse_compare
          left = parse_unary
          operator = peek
          return left unless %w[== != < <= > >=].include?(operator)
          @index += 1
          right = parse_unary
          type = infer(left)
          raise ArgumentError, 'STATE_MACHINE_GUARD_TYPE_MISMATCH' unless type == infer(right)
          raise ArgumentError, 'STATE_MACHINE_GUARD_TYPE_MISMATCH' if %w[< <= > >=].include?(operator) && type != 'Integer'
          [ { '==' => :eq, '!=' => :neq, '<' => :lt, '<=' => :lte, '>' => :gt, '>=' => :gte }.fetch(operator), left, right ]
        end

        def parse_unary
          return [:not, parse_unary].tap { |node| require_type(node.fetch(1), 'Bool') } if accept('!')
          parse_atom
        end

        def parse_atom
          token = consume or raise ArgumentError, 'STATE_MACHINE_GUARD_UNSUPPORTED'
          if token == '('
            node = parse_or
            raise ArgumentError, 'STATE_MACHINE_GUARD_UNSUPPORTED' unless accept(')')
            node
          elsif token == 'true' || token == 'false'
            [:literal, token == 'true']
          elsif token.match?(/\A\d+\z/)
            [:literal, Integer(token, 10)]
          elsif token.match?(INPUT_NAME)
            raise ArgumentError, "STATE_MACHINE_GUARD_INPUT_UNKNOWN:#{token}" if @domains && !@domains.key?(token)
            raise ArgumentError, "STATE_MACHINE_GUARD_INPUT_UNKNOWN:#{token}" unless @domains&.key?(token)
            [:input, token]
          else
            raise ArgumentError, 'STATE_MACHINE_GUARD_UNSUPPORTED'
          end
        end

        def infer(node)
          return node.fetch(1).is_a?(Integer) ? 'Integer' : 'Bool' if node.first == :literal
          return @domains&.fetch(node.fetch(1))&.fetch(:type) || 'Bool' if node.first == :input
          return 'Bool' if %i[not and or eq neq lt lte gt gte].include?(node.first)
          raise ArgumentError, 'STATE_MACHINE_GUARD_UNSUPPORTED'
        end

        def require_type(node, expected)
          raise ArgumentError, 'STATE_MACHINE_GUARD_TYPE_MISMATCH' unless infer(node) == expected
        end
        def peek = @tokens[@index]
        def accept(value)
          return false unless peek == value
          @index += 1
          true
        end
        def consume
          value = peek
          @index += 1 if value
          value
        end
      end

      def quint_invariant(expression, states, domains)
        invariant_domains = domains.dup
        converted = expression.gsub(/visited\(([A-Z]\w*)\)/) do
          state = Regexp.last_match(1)
          index = states.index(state) or raise ArgumentError, 'STATE_MACHINE_INVARIANT_STATE_UNKNOWN'
          invariant_domains["visited_#{index}"] = { type: 'Bool', values: [false, true] }
          "visited_#{index}"
        end
        guard_to_quint(parse_guard(converted, invariant_domains))
      rescue ArgumentError => error
        raise ArgumentError, "STATE_MACHINE_INVARIANT_UNSUPPORTED:#{error.message}"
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
