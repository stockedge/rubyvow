# frozen_string_literal: true

require_relative 'resources'
require 'digest'

module RubyVow
  module Runtime
    class LinearResourceError < StandardError; end
    class LinearResourceLeak < LinearResourceError; end
    class LinearSourceUnsupported < LinearResourceError; end
    class LinearLoopBreak < Exception; end
    class LinearLoopNext < Exception; end
    class LinearEarlyReturn < Exception
      attr_reader :value
      def initialize(value)
        @value = value
      end
    end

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
        analysis.fetch('parameters').each do |name|
          raise LinearResourceError, "source parameter binding #{name} is missing" unless @bindings.key?(name)
        end
        @resources = {}
        owned_values = {}.compare_by_identity
        linear_names = analysis.fetch('linear_locals')
        analysis.fetch('linear_locals').each do |name|
          raise LinearResourceError, "linear source binding #{name} is missing" unless @bindings.key?(name)
          value = @bindings.fetch(name)
          raise LinearResourceError, 'one object cannot back multiple linear locals' if owned_values.key?(value)
          owned_values[value] = name
          @resources[name] = { value: value, live: true, deferred: nil }
        end
        normalized.each do |name, value|
          next if linear_names.include?(name)
          owned_name = owned_values.keys.find { |owned| owned.equal?(value) }
          if owned_name
            raise LinearResourceError, "non-linear binding #{name} aliases linear resource #{owned_values.fetch(owned_name)}"
          end
          if contains_owned_reference?(value, owned_values, {}.compare_by_identity)
            raise LinearResourceError, "non-linear binding #{name} contains a linear resource alias"
          end
        end
        @deferred = []
        @primary_error = nil
        result = nil
        begin
          analysis.fetch('runtime_program').each do |instruction|
            result = execute_instruction(instruction)
            break if %w[return return_owned].include?(instruction.fetch('op'))
          end
        rescue LinearEarlyReturn => returned
          result = returned.value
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
          if instruction['block']
            execute_call(instruction.fetch('call'), block: instruction.fetch('block'))
          else
            execute_call(instruction.fetch('call'))
          end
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
        when 'discard_error'
          require_relative 'result'
          RubyVow::Runtime::Result.discard_error(resolve_value(instruction.fetch('value')), instruction.fetch('reason'))
        when 'if'
          truthy = !!resolve_value(instruction.fetch('condition'))
          truthy = !truthy if instruction['unless']
          branch = truthy ? instruction.fetch('then') : instruction.fetch('else')
          execute_instruction_sequence(branch)
        when 'rescue'
          begin
            body_value = execute_instruction_sequence(instruction.fetch('body'))
          rescue StandardError => error
            types = instruction.fetch('types')
            matches = types.any? do |type|
              case type
              when 'StandardError' then error.is_a?(StandardError)
              when 'RuntimeError' then error.is_a?(RuntimeError)
              when 'TypeError' then error.is_a?(TypeError)
              when 'ArgumentError' then error.is_a?(ArgumentError)
              else false
              end
            end
            raise unless matches
            execute_instruction_sequence(instruction.fetch('handler'))
          else
            instruction['else'] ? execute_instruction_sequence(instruction.fetch('else')) : body_value
          end
        when 'yield'
          block = @bindings[RubyVow::Analysis::LinearResources::BLOCK_BINDING]
          raise LocalJumpError, 'no block given (yield)' unless block
          raise LinearSourceUnsupported, 'yield binding must be a Proc' unless block.is_a?(Proc)
          block.call(*instruction.fetch('args').map { |argument| resolve_value(argument) })
        when 'loop'
          iterations = 0
          loop do
            truthy = !!resolve_value(instruction.fetch('condition'))
            truthy = !truthy if instruction['until']
            break unless truthy
            iterations += 1
            raise LinearSourceUnsupported, 'source loop exceeded the runtime replay bound' if iterations > 100_000
            begin
              execute_instruction_sequence(instruction.fetch('body'))
            rescue LinearLoopNext
              next
            rescue LinearLoopBreak
              break
            end
          end
          nil
        when 'break'
          raise LinearLoopBreak
        when 'next'
          raise LinearLoopNext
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

      def execute_instruction_sequence(instructions)
        value = nil
        instructions.each do |nested|
          value = execute_instruction(nested)
          raise LinearEarlyReturn, value if %w[return return_owned].include?(nested.fetch('op'))
        end
        value
      end

      def execute_call(call, cleanup: false, block: nil)
        receiver = @bindings.fetch(call.fetch(:receiver)) do
          raise LinearResourceError, "unbound resource operation receiver #{call[:receiver]}"
        end
        method = call.fetch(:method)
        raise LinearResourceError, "allowed resource operation #{call[:receiver]}.#{method} is unavailable" unless receiver.respond_to?(method)
        pending_moves = []
        borrowed_records = []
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
            borrowed_records << record
            record[:value]
          when 'move'
            name = argument.fetch(:name)
            record = resource(name)
            raise LinearResourceError, "resource #{name} was consumed" unless record[:live]
            raise LinearResourceError, "resource #{name} is reserved by defer" if
              record[:deferred] && record[:deferred] != 'errdefer' && !cleanup
            pending_moves << record
            record[:value]
          else
            raise LinearSourceUnsupported, "unsupported argument kind #{argument[:kind].inspect}"
          end
        end
        block_callback = nil
        verified_callable = nil
        callback_active = true
        yield_count = 0
        block_failure = nil
        if block
          raise LinearSourceUnsupported, 'yielding operation has no verified moved-resource ownership contract' if pending_moves.any?
          verified_callable = verify_callable_summary!(receiver, method, block.fetch('summary'))
          instructions = block.fetch('instructions')
          block_callback = proc do |*yielded|
            unless callback_active
              block_failure ||= LinearSourceUnsupported.new('verified callable invoked its block after returning')
              raise block_failure
            end
            if yield_count >= 1
              block_failure ||= LinearSourceUnsupported.new('verified callable yielded more than once')
              raise block_failure
            end
            raise LinearSourceUnsupported, 'verified callable yielded unsupported arguments' unless yielded.empty?
            yield_count += 1
            begin
              execute_block_scope(instructions)
            rescue Exception => error
              block_failure ||= error
              raise
            end
          end
        end
        consumption_summary = call[:consumption_summary]
        if consumption_summary
          raise LinearSourceUnsupported, 'verified consuming operation must receive exactly one moved resource' unless
            pending_moves.length == 1 && args.length == 1
          verified_callable = verify_consuming_callable!(receiver, method, consumption_summary)
        end
        begin
          result = if block
            verified_callable.call(*args, &block_callback)
          elsif consumption_summary
            verified_callable.call(*args)
          else
            receiver.public_send(method, *args)
          end
        rescue Exception => call_error
          if borrowed_alias_visible?(borrowed_records, receiver, call_error)
            record_borrow_alias_error(call_error, call[:receiver], method)
          end
          raise block_failure if block_failure
          raise
        ensure
          callback_active = false
        end
        if block
          raise block_failure if block_failure
          raise LinearSourceUnsupported, 'verified callable did not yield exactly once' unless yield_count == 1
        end
        if borrowed_alias_visible?(borrowed_records, receiver, result)
          raise LinearResourceError, "allowed resource operation #{call[:receiver]}.#{method} retained a borrowed linear resource"
        end
        # A consuming operation discharges ownership only after it returns
        # successfully. If it raises, the caller still owns the resource and
        # an errdefer registered for that resource must remain armed.
        pending_moves.each do |record|
          record[:live] = false
          record[:deferred] = nil
        end
        result
      end

      def verify_callable_summary!(receiver, method, summary)
        if summary['receiver_name'] && (!receiver.respond_to?(:name) || receiver.name != summary.fetch('receiver_name'))
          raise LinearSourceUnsupported, 'yielding callable receiver does not match the analyzed constant'
        end
        callable = receiver.method(method)
        if summary.fetch('singleton')
          raise LinearSourceUnsupported, 'yielding callable receiver does not own the analyzed singleton method' unless
            callable.owner.equal?(receiver.singleton_class)
        end
        location = callable.source_location
        raise LinearSourceUnsupported, 'yielding callable has no Ruby source location' unless location.is_a?(Array) && location.length == 2
        path, line = location
        real_path = File.realpath(path)
        raise LinearSourceUnsupported, 'yielding callable source path changed after analysis' unless real_path == summary.fetch('source_path')
        raise LinearSourceUnsupported, 'yielding callable definition line changed after analysis' unless line == summary.fetch('definition_line')
        raise LinearSourceUnsupported, 'yielding callable source digest changed after analysis' unless
          Digest::SHA256.file(real_path).hexdigest == summary.fetch('source_sha256')
        iseq = defined?(RubyVM::InstructionSequence) && RubyVM::InstructionSequence.of(callable)
        raise LinearSourceUnsupported, 'yielding callable bytecode is unavailable for independent binding' unless iseq
        body = iseq.to_a.last
        opcodes = body.is_a?(Array) ? body.grep(Array).map(&:first).select { |opcode| opcode.is_a?(Symbol) && !opcode.to_s.start_with?('RUBY_EVENT_') } : []
        unless opcodes == %i[invokeblock leave]
          raise LinearSourceUnsupported, 'loaded yielding callable is not the analyzed single-yield body'
        end
        callable
      rescue Errno::ENOENT, Errno::EACCES => error
        raise LinearSourceUnsupported, "cannot verify yielding callable source: #{error.message}"
      end

      def verify_consuming_callable!(receiver, method, summary)
        receiver_name = receiver.is_a?(Module) ? receiver.name : receiver.class.name
        raise LinearSourceUnsupported, 'consuming operation receiver differs from analyzed source' unless
          receiver_name == summary.fetch('receiver_name') && !receiver_name.to_s.empty?
        callable = receiver.method(method)
        singleton = summary.fetch('singleton')
        expected_owner = singleton ? receiver.singleton_class : receiver.class
        raise LinearSourceUnsupported, 'consuming operation owner differs from analyzed source' unless
          callable.owner.equal?(expected_owner)
        location = callable.source_location
        raise LinearSourceUnsupported, 'consuming operation has no Ruby source location' unless
          location.is_a?(Array) && location.length == 2
        path, line = location
        real_path = File.realpath(path)
        raise LinearSourceUnsupported, 'consuming operation source path changed after analysis' unless
          real_path == summary.fetch('source_path')
        raise LinearSourceUnsupported, 'consuming operation definition line changed after analysis' unless
          line == summary.fetch('definition_line')
        raise LinearSourceUnsupported, 'consuming operation source digest changed after analysis' unless
          Digest::SHA256.file(real_path).hexdigest == summary.fetch('source_sha256')
        analyzer = RubyVow::Analysis::LinearResources
        record = { 'consumes_linear' => true, 'source_path' => real_path,
          'target' => summary.fetch('target'), 'source_sha256' => summary.fetch('source_sha256') }
        expected = analyzer.send(:consuming_operation_summary, summary.fetch('receiver_name'), method,
          { "#{summary.fetch('receiver_name')}.#{method}" => record })
        raise LinearSourceUnsupported, 'consuming operation source no longer has the analyzed direct-close shape' unless
          expected == summary
        iseq = defined?(RubyVM::InstructionSequence) && RubyVM::InstructionSequence.of(callable)
        raise LinearSourceUnsupported, 'consuming operation bytecode is unavailable for independent binding' unless iseq
        instructions = iseq.disasm.lines.filter_map do |line_text|
          match = line_text.match(/^\s*\d+\s+([a-zA-Z0-9_]+)(?:\s+(.*?))?\s*$/)
          match && [match[1], match[2].to_s]
        end
        opcodes = instructions.map(&:first)
        unless opcodes == %w[getlocal_WC_0 opt_send_without_block leave] &&
            instructions[1][1].match?(/mid:close, argc:0/)
          raise LinearSourceUnsupported, 'loaded consuming operation is not the analyzed direct-close method'
        end
        callable
      rescue Errno::ENOENT, Errno::EACCES => error
        raise LinearSourceUnsupported, "cannot verify consuming operation source: #{error.message}"
      end

      def execute_block_scope(instructions)
        start = @deferred.length
        primary = nil
        value = nil
        begin
          value = execute_instruction_sequence(instructions)
        rescue Exception => error
          primary = error
          raise
        ensure
          finish_block_scope(start, primary)
        end
        value
      end

      def finish_block_scope(start, primary)
        entries = @deferred.slice!(start..).to_a.reverse
        failures = []
        fatal_cleanup = nil
        entries.each do |name, kind, call|
          record = @resources[name]
          next unless record && record[:live]
          if kind == 'errdefer' && !primary
            record[:deferred] = nil
            next
          end
          begin
            execute_call(call, cleanup: true)
          rescue Exception => error
            record[:deferred] = nil
            failures << { 'name' => name, 'class' => error.class.name, 'message' => error.message, 'exception' => error }
            fatal_cleanup ||= error unless error.is_a?(StandardError)
          end
        end
        if primary
          ResourceScope.new([]).send(:record_release_errors, primary, failures) unless failures.empty?
          raise fatal_cleanup, cause: primary if fatal_cleanup
        elsif fatal_cleanup
          raise fatal_cleanup, cause: failures.first.fetch('exception')
        elsif !failures.empty?
          raise ResourceReleaseError.new(failures), cause: failures.first.fetch('exception')
        end
      end

      def borrowed_alias_visible?(records, receiver, result = nil)
        return false if records.empty?
        borrowed_values = {}.compare_by_identity
        records.each { |record| borrowed_values[record[:value]] = true }
        return true if contains_owned_reference?(receiver, borrowed_values, {}.compare_by_identity)
        return true if contains_owned_reference?(result, borrowed_values, {}.compare_by_identity)
        @bindings.any? do |_name, value|
          !borrowed_values.key?(value) &&
            contains_owned_reference?(value, borrowed_values, {}.compare_by_identity)
        end
      end

      def record_borrow_alias_error(primary, receiver, method)
        failure = { 'name' => "#{receiver}.#{method} borrow", 'class' => LinearResourceError.name,
          'message' => "allowed resource operation #{receiver}.#{method} retained a borrowed linear resource",
          'exception' => LinearResourceError.new("allowed resource operation #{receiver}.#{method} retained a borrowed linear resource") }
        ResourceScope.new([]).send(:record_release_errors, primary, [failure])
      end

      def contains_owned_reference?(value, owned_values, seen)
        return true if owned_values.keys.any? { |owned| owned.equal?(value) }
        return false if value.nil? || value.is_a?(Numeric) || value.is_a?(Symbol) || value.equal?(true) || value.equal?(false)
        return false if seen.key?(value)
        seen[value] = true
        children = case value
                   when Array then value
                   when Hash then value.to_a.flatten
                   when Struct then value.each_pair.map { |_name, item| item }
                   else []
                   end
        instance_variables = Object.instance_method(:instance_variables).bind(value).call
        instance_variable_get = Object.instance_method(:instance_variable_get)
        children.concat(instance_variables.map { |name| instance_variable_get.bind(value).call(name) })
        children.any? { |child| contains_owned_reference?(child, owned_values, seen) }
      rescue TypeError
        true
      end
      private :contains_owned_reference?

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
