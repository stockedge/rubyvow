# frozen_string_literal: true

require "ripper"
require "digest"

module RV20OrderSource
  module_function

  def load(path)
    load_string(File.binread(path).force_encoding(Encoding::UTF_8))
  end

  def load_string(source)
    source = source.dup.force_encoding(Encoding::UTF_8)
    tree = Ripper.sexp(source)
    raise ArgumentError, "order source is not valid Ruby" unless source.valid_encoding? && tree
    top_level = Array(tree[1])
    modules = top_level.select { |node| node.is_a?(Array) && node[0] == :module }
    raise ArgumentError, "expected only one OrderFlow module" unless top_level.length == 1 && modules.length == 1
    module_node = modules.first
    raise ArgumentError, "expected one OrderFlow module" unless const_name(module_node[1]) == "OrderFlow"
    statements = Array(module_node.dig(2, 1)).reject { |node| node[0] == :void_stmt }
    assignments = statements.select { |node| node[0] == :assign }
    names = assignments.map { |node| const_name(node[1]) }
    raise ArgumentError, "order source constants are missing or duplicated" unless names.sort == %w[OPERATIONS STATES TRANSITIONS]
    constants = assignments.to_h do |node|
      [const_name(node[1]), unwrap_freeze(node[2])]
    end
    validate_apply_method!(statements)
    states = string_array(constants.fetch("STATES"))
    operations = string_array(constants.fetch("OPERATIONS"))
    transitions = transition_map(constants.fetch("TRANSITIONS"))
    raise ArgumentError, "order state or operation list is empty or duplicated" if
      states.empty? || operations.empty? || states.uniq.length != states.length || operations.uniq.length != operations.length
    raise ArgumentError, "transition refers to unknown state or operation" unless transitions.all? do |(state, operation), (target, ever_paid)|
      states.include?(state) && operations.include?(operation) && states.include?(target) && [true, false].include?(ever_paid)
    end
    raise ArgumentError, "order source has no transition cases" if transitions.empty?
    { "source_sha256" => Digest::SHA256.hexdigest(source), "states" => states, "operations" => operations,
      "transitions" => transitions, "source" => source }
  end

  def quint_case(machine, initial_state:, operation:)
    raise ArgumentError, "unknown source state or operation" unless machine.fetch("states").include?(initial_state) && machine.fetch("operations").include?(operation)
    initial_paid = %w[paid shipped].include?(initial_state)
    expression = transition_expression(machine, initial_state, initial_paid, operation)
    render_quint(machine, initial_state, initial_paid, expression)
  end

  def inject_transition(source, declaration)
    anchor = "    [\"paid\", \"cancel\"] => [\"cancelled\", true]"
    position = source.index(anchor)
    raise ArgumentError, "transition injection anchor missing or ambiguous" unless position && source.index(anchor, position + anchor.length).nil?
    source.sub(anchor, "#{anchor},\n    #{declaration}")
  end

  def quint_sequence(machine, initial_state:, operations:)
    raise ArgumentError, "unknown source state" unless machine.fetch("states").include?(initial_state)
    raise ArgumentError, "empty or unsupported order trace" unless operations.is_a?(Array) && !operations.empty? &&
      operations.all? { |operation| machine.fetch("operations").include?(operation) }
    status = initial_state
    ever_paid = %w[paid shipped].include?(status)
    expressions = operations.map do |operation|
      expression = transition_expression(machine, status, ever_paid, operation)
      if (target = machine.fetch("transitions")[[status, operation]])
        status, ever_paid = target
      end
      expression
    end
    body = expressions.each_with_index.map do |expression, index|
      "if (stepNo == #{index}) { #{expression} }"
    end.join(" else ") + " else order"
    render_quint(machine, initial_state, %w[paid shipped].include?(initial_state), body,
      step_no: true)
  end

  def transition_expression(machine, state, ever_paid, operation)
    target = machine.fetch("transitions")[[state, operation]]
    return "order" unless target
    status, paid = target
    "{ status: #{status.capitalize}, everPaid: #{paid} }"
  end

  def render_quint(machine, initial_state, initial_paid, expression, step_no: false)
    step_init = step_no ? "var stepNo: int\n" : ""
    statuses = machine.fetch("states").map(&:capitalize).join(" | ")
    initial_action = "{ order' = { status: #{initial_state.capitalize}, everPaid: #{initial_paid} } }"
    step_action = "{ order' = #{expression} }"
    if step_no
      initial_action = "all { order' = { status: #{initial_state.capitalize}, everPaid: #{initial_paid} }, stepNo' = 0 }"
      step_action = "all { stepNo' = stepNo + 1, order' = #{expression} }"
    end
    <<~QNT
      module order_flow {
        type Status = #{statuses}
        type Order = { status: Status, everPaid: bool }
        #{step_init.rstrip}
        var order: Order
        val shipping_requires_payment = order.status != Shipped or order.everPaid
        action init = #{initial_action}
        action step = #{step_action}
      }
    QNT
  end

  def transition_map(node)
    hash = node.fetch(1)
    pairs = hash.fetch(1)
    rows = pairs.map do |pair|
      key = pair.fetch(1)
      raise ArgumentError, "transition key must be a two-string array" unless key[0] == :array && key[1].length == 2
      state, operation = key.fetch(1).map { |entry| string_literal(entry) }
      value = pair.fetch(2)
      raise ArgumentError, "transition result must be [state, boolean]" unless value[0] == :array && value[1].length == 2
      target = string_literal(value.fetch(1).fetch(0))
      paid = boolean_literal(value.fetch(1).fetch(1))
      [[state, operation], [target, paid]]
    end
    raise ArgumentError, "duplicate order transition" unless rows.map(&:first).uniq.length == rows.length
    rows.to_h
  end

  def validate_apply_method!(statements)
    methods = statements.select { |node| node[0] == :defs }
    raise ArgumentError, "expected one self.apply method" unless methods.length == 1
    method = methods.first
    receiver_is_self = method.dig(1, 0) == :var_ref && method.dig(1, 1, 0) == :@kw && method.dig(1, 1, 1) == "self"
    method_name = method.dig(3, 1)
    params = Array(method.dig(4, 1, 1)).map { |token| token[1] }
    raise ArgumentError, "unsupported OrderFlow.apply signature" unless receiver_is_self && method_name == "apply" &&
      params == %w[status ever_paid operation]
    body = Array(method.dig(5, 1))
    assignment = body.first
    lookup = assignment && assignment[2]
    lookup_index = lookup && lookup[2]
    lookup_args = lookup_index && lookup_index[1]
    lookup_values = lookup_args && lookup_args[0]
    conditional = body.last
    fallback = conditional && conditional[3]
    raise ArgumentError, "unsupported OrderFlow.apply body" unless body.length == 2 && assignment[0] == :assign &&
      identifier(assignment[1]) == "target" && lookup && lookup[0] == :aref && const_name(lookup[1]) == "TRANSITIONS" &&
      lookup_index[0] == :args_add_block && lookup_values[0] == :array &&
      lookup_values[1].map { |node| identifier(node) } == %w[status operation] && conditional[0] == :ifop &&
      identifier(conditional[1]) == "target" && identifier(conditional[2]) == "target" && fallback[0] == :array &&
      fallback[1].map { |node| identifier(node) } == %w[status ever_paid]
  end

  def string_array(node)
    raise ArgumentError, "order list must be a literal string array" unless node[0] == :array
    node.fetch(1).map { |entry| string_literal(entry, array_entry: true) }
  end

  def string_literal(node, array_entry: false)
    token = if array_entry
              node
            else
              raise ArgumentError, "expected string literal" unless node[0] == :string_literal
              node.dig(1, 1)
            end
    raise ArgumentError, "expected plain string token" unless token.is_a?(Array) && token[0] == :@tstring_content
    token.fetch(1)
  end

  def boolean_literal(node)
    raise ArgumentError, "expected boolean literal" unless node[0] == :var_ref && node.dig(1, 0) == :@kw
    { "true" => true, "false" => false }.fetch(node.dig(1, 1))
  end

  def unwrap_freeze(node)
    return node unless node[0] == :call && node.dig(3, 1) == "freeze"
    node.fetch(1)
  end

  def const_name(node)
    return node.dig(1, 1) if node[0] == :const_ref && node.dig(1, 0) == :@const
    return node.dig(1, 1) if node[0] == :var_field && node.dig(1, 0) == :@const
    return node.dig(1, 1) if node[0] == :var_ref && node.dig(1, 0) == :@const
    nil
  end

  def identifier(node)
    return node.dig(1, 1) if node[0] == :var_ref && node.dig(1, 0) == :@ident
    return node.dig(1, 1) if node[0] == :var_field && node.dig(1, 0) == :@ident
    nil
  end
end
