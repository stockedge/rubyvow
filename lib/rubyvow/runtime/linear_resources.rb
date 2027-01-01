# frozen_string_literal: true

require_relative 'resources'

module RubyVow
  module Runtime
    class LinearResourceError < StandardError; end
    class LinearResourceLeak < LinearResourceError; end
    class LinearSourceUnsupported < LinearResourceError; end

    # Executes the resource subset lowered from a RubyVow method body. The
    # source is parsed before execution; constant receivers are resolved only
    # from the caller's explicit bindings, and unsupported syntax is rejected.
    class LinearScope
      def execute_source(source, bindings:, target: nil, allowed_operations: [])
        require_relative '../analysis/linear_resources'
        analysis = RubyVow::Analysis::LinearResources.analyze_source(source, target: target,
          allowed_operations: allowed_operations)
        unless analysis['status'] == 'TESTED' && analysis['source_derived'] == true
          raise LinearSourceUnsupported, analysis.fetch('errors', []).map { |item| item['message'] }.join('; ')
        end
        pairs = bindings.to_a
        normalized = pairs.map { |name, value| [name.to_s, value] }
        raise LinearResourceError, 'source binding names collide after string normalization' if normalized.map(&:first).uniq.length != normalized.length
        @bindings = normalized.to_h
        @resources = {}
        owned_values = {}.compare_by_identity
        analysis.fetch('linear_locals').each do |name|
          raise LinearResourceError, "linear source binding #{name} is missing" unless @bindings.key?(name)
          value = @bindings.fetch(name)
          raise LinearResourceError, 'one mutable object cannot back multiple linear locals' if !value.frozen? && owned_values.key?(value)
          owned_values[value] = name
          @resources[name] = { value: value, live: true, deferred: nil }
        end
        @deferred = []
        @primary_error = nil
        result = nil
        begin
          analysis.fetch('runtime_program').each do |instruction|
            result = execute_instruction(instruction)
          end
        rescue Exception => error
          @primary_error = error
          raise
        ensure
          finish_scope
        end
        result
      end

      private

      def execute_instruction(instruction)
        case instruction.fetch('op')
        when 'assign'
          @bindings[instruction.fetch('name')] = resolve_value(instruction.fetch('value'))
        when 'defer', 'errdefer'
          name = instruction.fetch('name')
          record = resource(name)
          raise LinearResourceError, "#{name} already has a deferred action" if record[:deferred]
          record[:deferred] = instruction.fetch('op')
          @deferred << [name, instruction.fetch('op'), instruction.fetch('call')]
        when 'call'
          execute_call(instruction.fetch('call'))
        when 'return_owned'
          name = instruction.fetch('name')
          record = resource(name)
          raise LinearSourceUnsupported, 'returning a deferred linear resource needs an owning caller scope' if record[:deferred]
          record[:live] = false
          record[:transferred] = true
          record[:value]
        when 'return'
          @bindings.fetch(instruction.fetch('name'))
        when 'raise'
          value = resolve_value(instruction.fetch('value'))
          raise value if value.is_a?(Exception)
          raise RuntimeError, value.to_s
        when 'value'
          resolve_value(instruction.fetch('value'))
        when 'move'
          source = instruction.fetch('name')
          target = instruction.fetch('target')
          record = resource(source)
          raise LinearResourceError, "cannot move deferred resource #{source}" if record[:deferred]
          raise LinearResourceError, "linear target #{target} already exists" if @resources.key?(target)
          @resources.delete(source)
          @resources[target] = record
          @bindings[target] = record[:value]
          @bindings.delete(source)
          record[:value]
        else
          raise LinearSourceUnsupported, "unsupported runtime instruction #{instruction['op'].inspect}"
        end
      end

      def execute_call(call, cleanup: false)
        receiver = @bindings.fetch(call.fetch(:receiver)) do
          raise LinearResourceError, "unbound resource operation receiver #{call[:receiver]}"
        end
        args = call.fetch(:args).map do |argument|
          case argument.fetch(:kind)
          when 'literal' then argument.fetch(:value)
          when 'local'
            name = argument.fetch(:name)
            raise LinearResourceError, "linear resource #{name} must be borrowed or moved explicitly" if @resources.key?(name)
            @bindings.fetch(name)
          when 'borrow'
            record = resource(argument.fetch(:name))
            raise LinearResourceError, "resource #{argument[:name]} was consumed" unless record[:live]
            record[:value]
          when 'move'
            name = argument.fetch(:name)
            record = resource(name)
            raise LinearResourceError, "resource #{name} was consumed" unless record[:live]
            raise LinearResourceError, "resource #{name} is reserved by defer" if record[:deferred] && !cleanup
            record[:live] = false
            record[:deferred] = nil
            record[:value]
          else
            raise LinearSourceUnsupported, "unsupported argument kind #{argument[:kind].inspect}"
          end
        end
        receiver.public_send(call.fetch(:method), *args)
      end

      def resolve_value(template)
        case template.fetch(:kind)
        when 'literal' then template.fetch(:value)
        when 'local'
          name = template.fetch(:name)
          raise LinearResourceError, "linear resource #{name} cannot escape as a value" if @resources.key?(name)
          @bindings.fetch(name)
        else raise LinearSourceUnsupported, "unsupported source value #{template[:kind].inspect}"
        end
      end

      def resource(name)
        record = @resources[name.to_s]
        raise LinearResourceError, "linear resource #{name} is not live" unless record && record[:live]
        record
      end

      def finish_scope
        failures = []
        fatal_cleanup = nil
        @deferred.reverse_each do |name, kind, call|
          next if kind == 'errdefer' && !@primary_error
          record = @resources[name]
          next unless record && record[:live]
          begin
            execute_call(call, cleanup: true)
          rescue Exception => error
            failures << { 'name' => name, 'class' => error.class.name, 'message' => error.message, 'exception' => error }
            fatal_cleanup ||= error unless error.is_a?(StandardError)
          end
        end
        leaks = @resources.select { |_name, record| record[:live] && !record[:transferred] }.keys
        leaks.each do |name|
          failures << { 'name' => name, 'class' => LinearResourceLeak.name,
            'message' => "linear resource #{name} was not consumed on scope exit",
            'exception' => LinearResourceLeak.new("linear resource #{name} was not consumed on scope exit") }
        end
        if @primary_error
          ResourceScope.new([]).send(:record_release_errors, @primary_error, failures) unless failures.empty?
          raise fatal_cleanup, cause: @primary_error if fatal_cleanup
        elsif fatal_cleanup
          raise fatal_cleanup, cause: failures.first.fetch('exception')
        elsif !failures.empty?
          raise ResourceReleaseError.new(failures), cause: failures.first.fetch('exception')
        end
      end
    end
  end
end
