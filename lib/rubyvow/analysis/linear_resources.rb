# frozen_string_literal: true

require 'digest'
require 'prism'
require 'set'
require_relative 'services'
require_relative '../frontend/source'
require_relative 'yield_counts'

module RubyVow
  module Analysis
    # Lowers a deliberately small, source-derived linear-resource body into the
    # same event model used by Services. Calls require explicit constant
    # receivers and are retained as instructions for the runtime executor.
    module LinearResources
      module_function
      BLOCK_BINDING = '__rubyvow_runtime_block__'.freeze

      def lower(body, linear_locals: [], local_names: nil, allowed_operations: [], result_locals: [], inside_loop: false,
                yield_bound: nil)
        source = body.to_s
        source_locals = Array(local_names || linear_locals).map(&:to_s)
        probe_source = inside_loop ? "while true;\n#{source}\nend" : source
        parsed = Prism.parse("def __rubyvow_linear_probe(#{source_locals.join(', ')});\n#{probe_source}\nend\n")
        return failure('LINEAR_SOURCE_PARSE', parsed.errors.first.message) unless parsed.success?
        top_level = parsed.value.statements&.body
        return failure('LINEAR_SOURCE_SHAPE', 'lowered source must contain exactly one synthetic method definition') unless
          top_level&.length == 1 && top_level.first.is_a?(Prism::DefNode) && top_level.first.name == :__rubyvow_linear_probe
        method_body = top_level.first.body
        return failure('LINEAR_SOURCE_CONTROL_FLOW', 'implicit method rescue or ensure is outside the linear source subset') unless
          method_body.nil? || method_body.is_a?(Prism::StatementsNode)
        nodes = method_body&.body || []
        if inside_loop
          return failure('LINEAR_SOURCE_CONTROL_FLOW', 'loop control context must contain one synthetic loop') unless
            nodes.length == 1 && nodes.first.is_a?(Prism::WhileNode)
          nodes = nodes.first.statements&.body || []
        end
        return failure('LINEAR_SOURCE_EMPTY', 'resource source body is empty') if nodes.empty?
        if nodes.length == 1 && nodes.first.is_a?(Prism::BeginNode)
          block = nodes.first
          if block.rescue_clause
            rescue_node = block.rescue_clause
            return failure('LINEAR_SOURCE_RESCUE', 'multiple rescue clauses are outside the resource subset') if rescue_node.subsequent
            rescue_types = Array(rescue_node.exceptions).map { |exception| constant_name(exception) }
            rescue_types = ['StandardError'] if rescue_types.empty?
            supported_rescues = %w[StandardError RuntimeError TypeError ArgumentError]
            return failure('LINEAR_SOURCE_RESCUE', 'rescue type must be a supported static StandardError subtype') unless
              rescue_types.all? { |type| supported_rescues.include?(type) }
            return failure('LINEAR_SOURCE_RESCUE', 'rescue exception variable is outside the resource subset') if rescue_node.reference
            body_source = block.statements&.location&.slice.to_s
            rescue_source = rescue_node.statements&.location&.slice.to_s
            else_source = block.else_clause&.statements&.location&.slice.to_s
            body_lowered = lower(body_source.empty? ? 'nil' : body_source, linear_locals: linear_locals,
              local_names: local_names, allowed_operations: allowed_operations, result_locals: result_locals,
              yield_bound: yield_bound)
            rescue_lowered = lower(rescue_source.empty? ? 'nil' : rescue_source, linear_locals: linear_locals,
              local_names: local_names, allowed_operations: allowed_operations, result_locals: result_locals,
              yield_bound: yield_bound)
            else_lowered = if block.else_clause
              lower(else_source.empty? ? 'nil' : else_source, linear_locals: linear_locals,
                local_names: local_names, allowed_operations: allowed_operations, result_locals: result_locals)
            end
            cleanup_lowered = nil
            if block.ensure_clause
              cleanup_nodes = block.ensure_clause.statements&.body || []
              cleanup_lines = cleanup_nodes.map do |cleanup|
                return failure('LINEAR_SOURCE_ENSURE', 'ensure cleanup must be an allowlisted static consuming call') unless
                  cleanup.is_a?(Prism::CallNode) && operation_template(cleanup, Array(linear_locals).map(&:to_s).to_set, allowed_operations)
                "defer #{cleanup.location.slice}"
              end
              return failure('LINEAR_SOURCE_ENSURE', 'empty ensure cleanup is not a resource guarantee') if cleanup_lines.empty?
              cleanup_lowered = lower(cleanup_lines.reverse.join("\n"), linear_locals: linear_locals,
                local_names: local_names, allowed_operations: allowed_operations, result_locals: result_locals,
                yield_bound: yield_bound)
            end
            failed = [body_lowered, rescue_lowered, else_lowered, cleanup_lowered].compact.find { |item| item[:status] != 'TESTED' }
            return failure('LINEAR_SOURCE_RESCUE', failed[:message]) if failed
            mutating = %w[release move escape defer errdefer return_owned]
            body_exception_paths = body_lowered.fetch(:paths).select { |path| path.fetch('outcome') == 'exception' }
            return failure('LINEAR_SOURCE_RESCUE', 'rescue path must begin with the same live ownership state') if
              body_exception_paths.any? { |path| path.fetch('events').any? { |event| mutating.include?(event['op']) } }
            rescued_paths = []
            body_normal_paths = body_lowered.fetch(:paths).select { |path| path.fetch('outcome') == 'normal' }
            return failure('LINEAR_SOURCE_RESCUE', 'else path must begin with the same live ownership state') if
              else_lowered && body_normal_paths.any? { |path| path.fetch('events').any? { |event| mutating.include?(event['op']) } }
            paths = []
            body_normal_paths.each do |body_path|
              if else_lowered
                else_lowered.fetch(:paths).each do |else_path|
                  body_events = body_path.fetch('events').reject { |event| %w[acquire scope_exit].include?(event['op']) }
                  else_events = else_path.fetch('events').reject { |event| %w[acquire scope_exit].include?(event['op']) }
                  paths << { 'outcome' => else_path.fetch('outcome'),
                    'events' => body_path.fetch('events').select { |event| event['op'] == 'acquire' } + body_events + else_events + [{ 'op' => 'scope_exit' }] }
                end
              else
                paths << body_path
              end
            end
            body_exception_paths.each do |path|
              exception_class = path['exception_class']
              caught = exception_class.nil? || rescue_types.any? { |type| type == 'StandardError' || type == exception_class }
              unless caught
                paths << path
                next
              end
              rescued_paths.concat(rescue_lowered.fetch(:paths))
              paths << path if exception_class.nil?
            end
            paths.concat(rescued_paths)
            cleanup_events = cleanup_lowered ? cleanup_lowered.fetch(:path).fetch('events').reject do |event|
              %w[acquire scope_exit].include?(event['op'])
            end : []
            paths = paths.map do |path|
              prefix = path.fetch('events').select { |event| event['op'] == 'acquire' }
              suffix = path.fetch('events').reject { |event| %w[acquire scope_exit].include?(event['op']) }
              path.merge('events' => prefix + cleanup_events + suffix + [{ 'op' => 'scope_exit' }])
            end
            return failure('LINEAR_SOURCE_RESCUE', 'rescue handler must complete normally on every handled path') if
              rescued_paths.any? { |path| path.fetch('outcome') != 'normal' }
            rescue_types = rescue_types.sort
            rescue_instruction = { 'op' => 'rescue', 'types' => rescue_types,
              'body' => body_lowered.fetch(:instructions), 'handler' => rescue_lowered.fetch(:instructions),
              'else' => else_lowered ? else_lowered.fetch(:instructions) : nil }
            cleanup_instructions = cleanup_lowered ? cleanup_lowered.fetch(:instructions) : []
            return { status: 'TESTED', path: paths.last, paths: paths,
              instructions: cleanup_instructions + [rescue_instruction],
              linear_locals: Array(linear_locals).map(&:to_s) }
          end
          ensure_node = block.ensure_clause
          return failure('LINEAR_SOURCE_CONTROL_FLOW', 'begin without ensure has no resource cleanup semantics') unless ensure_node
          cleanup_nodes = ensure_node.statements&.body || []
          cleanup_lines = cleanup_nodes.map do |cleanup|
            return failure('LINEAR_SOURCE_ENSURE', 'ensure cleanup must be an allowlisted static consuming call') unless
              cleanup.is_a?(Prism::CallNode) && operation_template(cleanup, Array(linear_locals).map(&:to_s).to_set, allowed_operations)
            "defer #{cleanup.location.slice}"
          end
          return failure('LINEAR_SOURCE_ENSURE', 'empty ensure cleanup is not a resource guarantee') if cleanup_lines.empty?
          body_source = block.statements&.location&.slice.to_s
          return failure('LINEAR_SOURCE_CONTROL_FLOW', 'statements before a terminal begin/ensure are not supported yet') unless nodes.length == 1
          return lower((cleanup_lines.reverse + [body_source]).join("\n"), linear_locals: linear_locals,
            local_names: local_names, allowed_operations: allowed_operations, result_locals: result_locals,
            yield_bound: yield_bound)
        end
        events = Array(linear_locals).map { |name| { 'op' => 'acquire', 'name' => name.to_s } }
        instructions = []
        exception_paths = []
        terminal_paths = []
        normal_paths = nil
        emit = lambda do |event|
          if normal_paths
            normal_paths.each { |path| path << event.dup }
            events = normal_paths.first
          else
            events << event
          end
        end
        outcome = 'normal'
        outcome_class = nil
        linear = Array(linear_locals).map(&:to_s).to_set
        locals = source_locals.to_set
        deferred = {}
        nodes.each do |node|
          if node.is_a?(Prism::IfNode) || node.is_a?(Prism::UnlessNode)
            condition = value_template(node.predicate, linear)
            return failure('LINEAR_SOURCE_CONTROL_FLOW', 'conditional resource path needs a literal or declared local condition') unless condition &&
              (condition[:kind] == 'literal' && [true, false].include?(condition[:value]) ||
               condition[:kind] == 'local' && locals.include?(condition[:name]))
            alternative = node.is_a?(Prism::UnlessNode) ? node.else_clause : node.subsequent
            return failure('LINEAR_SOURCE_CONTROL_FLOW', 'elsif chains are outside the linear source subset') if
              node.is_a?(Prism::IfNode) && alternative && !alternative.is_a?(Prism::ElseNode)
            arm_sources = [node.statements&.location&.slice.to_s, alternative&.statements&.location&.slice.to_s]
            lowered = arm_sources.map do |arm_source|
              lower(arm_source.empty? ? 'nil' : arm_source, linear_locals: linear.to_a,
                local_names: locals.to_a, allowed_operations: allowed_operations, result_locals: result_locals,
                inside_loop: inside_loop, yield_bound: yield_bound)
            end
            failed = lowered.find { |item| item[:status] != 'TESTED' }
            return failure('LINEAR_SOURCE_BRANCH', failed[:message]) if failed
            arm_paths = lowered.map do |item|
              item.fetch(:paths).map do |path|
                path.merge('events' => path.fetch('events').reject { |event| %w[acquire scope_exit].include?(event['op']) })
              end
            end
            state_effects = arm_paths.flatten(1).map do |path|
              path.fetch('events').select { |event| %w[release move escape defer errdefer return_owned].include?(event['op']) }
            end
            return failure('LINEAR_SOURCE_BRANCH', 'conditional arms must leave the same live-resource and cleanup state') unless
              state_effects.uniq.length == 1
            prefixes = normal_paths || [events]
            normal_paths = prefixes.flat_map do |prefix|
              arm_paths.flatten(1).select { |path| path.fetch('outcome') == 'normal' }
                .map { |path| prefix + path.fetch('events').map(&:dup) }
            end
            arm_paths.each do |paths|
              paths.select { |path| path.fetch('outcome') == 'exception' }.each do |path|
                prefixes.each do |prefix|
                  exception_paths << { 'outcome' => 'exception',
                    'events' => prefix + path.fetch('events') + [{ 'op' => 'scope_exit' }] }
                end
              end
              paths.reject { |path| %w[normal exception].include?(path.fetch('outcome')) }.each do |path|
                prefixes.each do |prefix|
                  suffix = path.fetch('events').reject { |event| event['op'] == 'scope_exit' }
                  terminal_paths << { 'outcome' => path.fetch('outcome'), 'events' => prefix + suffix }
                end
              end
            end
            events = normal_paths.first if normal_paths.any?
            branch_deferred = lowered.flat_map { |item| deferred_instructions(item.fetch(:instructions)) }
              .uniq { |instruction| [instruction.fetch('op'), instruction.fetch('name')] }
            branch_deferred.each do |instruction|
              name = instruction.fetch('name')
              return failure('LINEAR_SOURCE_DEFER', "#{name} already has a deferred action") if deferred.key?(name)
              deferred[name] = instruction.fetch('op')
            end
            instructions << { 'op' => 'if', 'unless' => node.is_a?(Prism::UnlessNode), 'condition' => condition,
              'then' => lowered[0].fetch(:instructions), 'else' => lowered[1].fetch(:instructions) }
            break if normal_paths.empty?
            next
          end
          if node.is_a?(Prism::WhileNode) || node.is_a?(Prism::UntilNode)
            condition = value_template(node.predicate, linear)
            return failure('LINEAR_SOURCE_LOOP', 'loop condition must be a literal or declared local Boolean') unless condition &&
              (condition[:kind] == 'literal' && [true, false].include?(condition[:value]) ||
               condition[:kind] == 'local' && locals.include?(condition[:name]))
            body_source = node.statements&.location&.slice.to_s
            body = lower(body_source.empty? ? 'nil' : body_source, linear_locals: linear.to_a,
              local_names: locals.to_a, allowed_operations: allowed_operations, result_locals: result_locals,
              inside_loop: true, yield_bound: yield_bound)
            return failure('LINEAR_SOURCE_LOOP', body[:message]) unless body[:status] == 'TESTED'
            forbidden = %w[release move escape defer errdefer return_owned]
            backedge_paths = body.fetch(:paths).select { |path| %w[normal next].include?(path.fetch('outcome')) }
            return failure('LINEAR_SOURCE_LOOP', 'loop body must preserve the exact live-resource state at every backedge') if
              backedge_paths.any? { |path| path.fetch('events').any? { |event| forbidden.include?(event['op']) } }
            prefixes = normal_paths || [events]
            body.fetch(:paths).select { |path| path.fetch('outcome') == 'exception' }.each do |path|
              prefixes.each do |prefix|
                suffix = path.fetch('events').reject { |event| %w[acquire scope_exit].include?(event['op']) }
                exception_paths << { 'outcome' => 'exception', 'events' => prefix + suffix + [{ 'op' => 'scope_exit' }] }
              end
            end
            inverted = node.is_a?(Prism::UntilNode)
            always_enters = condition[:kind] == 'literal' && (condition[:value] != inverted)
            break_paths = body.fetch(:paths).select { |path| path.fetch('outcome') == 'break' }
            continuing_paths = body.fetch(:paths).select { |path| %w[normal next].include?(path.fetch('outcome')) }
            return_paths = body.fetch(:paths).select { |path| path.fetch('outcome') == 'return' }
            exit_suffixes = break_paths.map do |path|
              path.fetch('events').reject { |event| %w[acquire scope_exit break].include?(event['op']) }
            end
            exit_value = inverted
            backedge_safe = condition[:kind] == 'local' && loop_backedge_safe?(body.fetch(:instructions), condition[:name], exit_value)
            if always_enters && exit_suffixes.empty? && return_paths.empty? ||
                condition[:kind] == 'local' && exit_suffixes.empty? && return_paths.empty? && !backedge_safe
              return failure('LINEAR_SOURCE_LOOP', 'loop must have a break or an unconditional exit-setting assignment before each backedge')
            end
            if continuing_paths.any? && !backedge_safe
              return failure('LINEAR_SOURCE_LOOP', 'normal and next backedges must establish a fixed point with an exit-setting condition')
            end
            normal_paths = prefixes.flat_map do |prefix|
              zero_exit = always_enters ? [] : [prefix.dup]
              zero_exit + exit_suffixes.map { |suffix| prefix + suffix.map(&:dup) }
            end
            return_paths.each do |path|
              suffix = path.fetch('events').reject { |event| %w[acquire scope_exit].include?(event['op']) }
              prefixes.each do |prefix|
                terminal_paths << { 'outcome' => 'return', 'events' => prefix + suffix.map(&:dup) }
              end
            end
            events = normal_paths.first || events
            instructions << { 'op' => 'loop', 'until' => inverted, 'condition' => condition,
              'body' => body.fetch(:instructions) }
            next
          end
          if node.is_a?(Prism::BreakNode) || node.is_a?(Prism::NextNode)
            return failure('LINEAR_SOURCE_LOOP_CONTROL', 'break and next cannot carry values in the linear source subset') if
              node.arguments&.arguments&.any?
            kind = node.is_a?(Prism::BreakNode) ? 'break' : 'next'
            emit.call({ 'op' => kind })
            instructions << { 'op' => kind }
            outcome = kind
            break
          end
          if node.is_a?(Prism::CaseNode) || node.is_a?(Prism::BeginNode) || node.is_a?(Prism::BlockNode) || node.is_a?(Prism::LambdaNode)
            return failure('LINEAR_SOURCE_CONTROL_FLOW', 'branches, loops, blocks, and explicit ensure are outside the linear source subset')
          end
          if node.is_a?(Prism::CallNode) && node.block
            callable = operation_template(node, linear, allowed_operations)
            return failure('LINEAR_SOURCE_BLOCK', 'block call needs a statically resolved allowlisted operation') unless callable
            return failure('LINEAR_SOURCE_OPAQUE_OWNERSHIP', 'move into a yielding call needs a separate verified ownership contract') if
              callable[:args].any? { |argument| argument[:kind] == 'move' }
            summary = callable_yield_summary(callable[:receiver], callable[:method], allowed_operations)
            unless summary
              return refutation('RESOURCE_ESCAPE', 'linear resource is captured by an unverified block') if
                references_linear_value?(node.block, linear)
              return failure('LINEAR_SOURCE_BLOCK', 'callable operation needs source-bound exactly-once yield evidence')
            end
            return failure('LINEAR_SOURCE_BLOCK', 'yielding callable accepts no arguments in the supported block subset') unless callable[:args].empty?
            return failure('LINEAR_SOURCE_BLOCK', 'block parameters are outside the supported block subset') if node.block.parameters
            block_source = node.block.body&.location&.slice.to_s
            block_lowered = lower(block_source.empty? ? 'nil' : block_source,
              linear_locals: linear.to_a, local_names: locals.to_a,
              allowed_operations: allowed_operations, result_locals: result_locals,
              inside_loop: inside_loop, yield_bound: yield_bound)
            return failure('LINEAR_SOURCE_BLOCK', block_lowered[:message]) unless block_lowered[:status] == 'TESTED'
            block_deferred = deferred_instructions(block_lowered.fetch(:instructions))
            return failure('LINEAR_SOURCE_BLOCK', 'block cleanup conflicts with an already deferred resource') if
              block_deferred.any? { |instruction| deferred.key?(instruction.fetch('name')) }
            return failure('LINEAR_SOURCE_BLOCK', 'block may not return or perform nonlocal control flow') if
              block_lowered.fetch(:paths).any? { |path| !%w[normal exception].include?(path.fetch('outcome')) }
            prefixes = normal_paths || [events]
            normal_block_paths = block_lowered.fetch(:paths).select { |path| path.fetch('outcome') == 'normal' }
            exception_block_paths = block_lowered.fetch(:paths).select { |path| path.fetch('outcome') == 'exception' }
            normal_paths = prefixes.flat_map do |prefix|
              normal_block_paths.map do |path|
                suffix = block_scope_events(path.fetch('events'), exceptional: false)
                prefix + suffix.map(&:dup)
              end
            end
            exception_block_paths.each do |path|
              suffix = block_scope_events(path.fetch('events'), exceptional: true)
              prefixes.each do |prefix|
                exception_paths << { 'outcome' => 'exception', 'events' => prefix + suffix.map(&:dup) + [{ 'op' => 'scope_exit' }] }
              end
            end
            events = normal_paths.first if normal_paths.any?
            instructions << { 'op' => 'call', 'call' => callable,
              'block' => { 'instructions' => block_lowered.fetch(:instructions), 'summary' => summary } }
            break if normal_paths.empty?
            next
          end
          if node.is_a?(Prism::YieldNode)
            return failure('LINEAR_SOURCE_YIELD', 'yield requires a verified yields cardinality') unless yield_bound
            return failure('LINEAR_SOURCE_YIELD', 'yield is not supported while this method owns linear resources') unless
              Array(linear_locals).empty?
            args = Array(node.arguments&.arguments).map { |argument| value_template(argument, linear) }
            return failure('LINEAR_SOURCE_YIELD', 'yield arguments must be literals or non-linear locals') if args.any?(&:nil?)
            instructions << { 'op' => 'yield', 'args' => args }
            next
          end
          if node.is_a?(Prism::ReturnNode)
            return failure('LINEAR_SOURCE_RETURN', 'return may contain at most one value') if node.arguments&.arguments&.length.to_i > 1
            value = node.arguments&.arguments&.first
            if value.is_a?(Prism::CallNode) && value.name == :move && local_argument(value)
              name = local_argument(value)
              return failure('LINEAR_SOURCE_MOVE_AFTER_DEFER', "deferred linear resource #{name} cannot be returned by move") if deferred.include?(name)
              emit.call({ 'op' => 'return_owned', 'name' => name })
              instructions << { 'op' => 'return_owned', 'name' => name }
            elsif value.is_a?(Prism::LocalVariableReadNode) && linear.include?(value.name.to_s)
              name = value.name.to_s
              emit.call({ 'op' => 'escape', 'name' => name })
              instructions << { 'op' => 'return', 'name' => name }
            else
              return failure('LINEAR_SOURCE_RETURN', 'return may only return a non-linear value or move an owned linear value')
            end
            outcome = 'return'
            break
          end
          if node.is_a?(Prism::LocalVariableWriteNode)
            if linear.include?(node.name.to_s) && node.value.is_a?(Prism::CallNode) && node.value.name == :move
              source_name = local_argument(node.value)
              return failure('LINEAR_SOURCE_MOVE', 'move assignment needs a linear local source') unless source_name && linear.include?(source_name)
              return failure('LINEAR_SOURCE_MOVE_AFTER_DEFER', "deferred linear resource #{source_name} cannot be moved") if deferred.include?(source_name)
              emit.call({ 'op' => 'move', 'name' => source_name, 'target' => node.name.to_s })
              instructions << { 'op' => 'move', 'name' => source_name, 'target' => node.name.to_s }
              linear << node.name.to_s
              linear.delete(source_name)
            elsif linear.include?(node.name.to_s)
              return failure('LINEAR_SOURCE_REASSIGN', 'linear local reassignment must use move')
            else
              template = value_template(node.value, linear)
              return failure('LINEAR_SOURCE_EXPRESSION', 'unsupported assignment expression') unless template
              return failure('LINEAR_SOURCE_ALIAS', 'linear resource aliases require an explicit move') if
                template[:kind] == 'local' && linear.include?(template[:name])
              return failure('LINEAR_SOURCE_LOCAL', "assignment reads undeclared local #{template[:name]}") if
                template[:kind] == 'local' && !locals.include?(template[:name])
              instructions << { 'op' => 'assign', 'name' => node.name.to_s, 'value' => template }
              locals << node.name.to_s
            end
            next
          end
          if [Prism::GlobalVariableWriteNode, Prism::InstanceVariableWriteNode,
              Prism::ClassVariableWriteNode, Prism::ConstantWriteNode, Prism::ConstantPathWriteNode].any? do |type|
               node.is_a?(type)
             end && references_linear_value?(node, linear)
            return refutation('RESOURCE_ESCAPE', 'linear resource cannot be stored in global, instance, class, or constant state')
          end
          if node.is_a?(Prism::CallNode) && node.receiver.nil? && %i[defer errdefer].include?(node.name)
            inner = node.arguments&.arguments&.fetch(0, nil)
            return failure('LINEAR_SOURCE_DEFER', 'defer requires one static consuming operation') unless node.arguments&.arguments&.length == 1
            lowered_call = operation_template(inner, linear, allowed_operations)
            return failure('LINEAR_SOURCE_DEFER', 'defer target must consume exactly one moved linear local') unless
              lowered_call && lowered_call[:args].count { |arg| arg[:kind] == 'move' } == 1
            return failure('LINEAR_SOURCE_LOCAL', 'deferred operation reads an undeclared local') if
              lowered_call[:args].any? { |arg| arg[:kind] == 'local' && !locals.include?(arg[:name]) }
            name = lowered_call[:args].find { |arg| arg[:kind] == 'move' }.fetch(:name)
            return failure('LINEAR_SOURCE_DEFER', "#{name} already has a deferred action") if deferred.key?(name)
            deferred[name] = node.name.to_s
            emit.call({ 'op' => node.name.to_s, 'name' => name })
            instructions << { 'op' => node.name.to_s, 'name' => name, 'call' => lowered_call }
            next
          end
          if node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :raise
            return failure('LINEAR_SOURCE_RAISE', 'raise needs a literal message or statically named exception') unless node.arguments&.arguments&.length == 1
            arg = value_template(node.arguments.arguments.first, linear)
            return failure('LINEAR_SOURCE_RAISE', 'dynamic exception expression is unsupported') unless arg
            instructions << { 'op' => 'raise', 'value' => arg }
            outcome = 'exception'
            outcome_class = 'RuntimeError'
            break
          end
          if node.is_a?(Prism::CallNode) && node.name == :discard_error &&
              (node.receiver.nil? || constant_name(node.receiver) == 'RubyVow::Runtime::Result')
            args = node.arguments&.arguments || []
            positional = args.reject { |argument| argument.is_a?(Prism::KeywordHashNode) }
            keywords = args.find { |argument| argument.is_a?(Prism::KeywordHashNode) }
            reason_pair = keywords&.elements&.one? && keywords.elements.first
            keyword_reason = reason_pair.value if reason_pair.is_a?(Prism::AssocNode) &&
              reason_pair.key.is_a?(Prism::SymbolNode) && reason_pair.key.value == 'reason'
            reason = positional[1] || keyword_reason
            return failure('LINEAR_DISCARD_ERROR', 'discard_error requires one Result and a non-empty literal reason') unless
              (positional.length == 2 && keywords.nil? || positional.length == 1 && keyword_reason) &&
              reason.is_a?(Prism::StringNode) && !reason.unescaped.strip.empty?
            if references_linear_value?(positional.first, linear)
              return refutation('LINEAR_DISCARD_ERROR', 'discard_error cannot discard a linear value or a Result containing one')
            end
            unless positional.first.is_a?(Prism::LocalVariableReadNode) && result_locals.include?(positional.first.name.to_s)
              return refutation('LINEAR_DISCARD_ERROR', 'discard_error requires a statically known Result value')
            end
            return failure('LINEAR_SOURCE_LOCAL', 'discard_error reads an undeclared local') if
              positional.first.is_a?(Prism::LocalVariableReadNode) && !locals.include?(positional.first.name.to_s)
            value = value_template(positional.first, linear)
            return failure('LINEAR_SOURCE_EXPRESSION', 'discard_error accepts a supported Result local or literal') unless value
            instructions << { 'op' => 'discard_error', 'value' => value, 'reason' => reason.unescaped }
            next
          end
          if node.is_a?(Prism::CallNode)
            call = operation_template(node, linear, allowed_operations)
            return failure('LINEAR_SOURCE_CALL', 'resource calls need a static constant receiver and supported arguments') unless call
            return failure('LINEAR_SOURCE_LOCAL', 'resource operation reads an undeclared local') if
              call[:args].any? { |arg| arg[:kind] == 'local' && !locals.include?(arg[:name]) }
            moved = call[:args].select { |arg| arg[:kind] == 'move' }
            borrowed = call[:args].select { |arg| arg[:kind] == 'borrow' }
            return failure('LINEAR_SOURCE_MOVE_ARITY', 'one operation may move at most one linear resource') if moved.length > 1
            return failure('LINEAR_SOURCE_MOVE_AFTER_DEFER', 'deferred linear resource can only be borrowed before scope exit') if
              moved.any? { |arg| deferred.key?(arg[:name]) && deferred[arg[:name]] != 'errdefer' }
            if moved.any?
              summary = consuming_operation_summary(call.fetch(:receiver), call.fetch(:method), allowed_operations)
              return failure('LINEAR_SOURCE_OPAQUE_OWNERSHIP', 'move to an ordinary call needs a source-bound direct-close consuming-operation contract') unless summary
              call[:consumption_summary] = summary
            end
            exception_events = normal_paths ? normal_paths.map(&:dup) : [events.dup]
            moved.each { |arg| emit.call({ 'op' => 'release', 'name' => arg.fetch(:name) }) }
            borrowed.each { |arg| emit.call({ 'op' => 'borrow', 'name' => arg.fetch(:name) }) }
            call[:args].select { |arg| arg[:kind] == 'local' && linear.include?(arg[:name]) }.each do |arg|
              emit.call({ 'op' => 'escape', 'name' => arg.fetch(:name) })
            end
            # Every external operation may raise unless a separate effect
            # contract proves otherwise. Capture its exception exit before
            # later source statements can register cleanup.
            exception_events.each do |prefix|
              exception_paths << { 'outcome' => 'exception', 'events' => prefix + [{ 'op' => 'scope_exit' }] }
            end
            instructions << { 'op' => 'call', 'call' => call }
            next
          end
          if node.is_a?(Prism::LocalVariableReadNode) && linear.include?(node.name.to_s)
            emit.call({ 'op' => 'escape', 'name' => node.name.to_s })
            instructions << { 'op' => 'return', 'name' => node.name.to_s }
            outcome = 'return'
            break
          end
          if node.is_a?(Prism::LocalVariableReadNode) && !locals.include?(node.name.to_s)
            return failure('LINEAR_SOURCE_LOCAL', "read of undeclared local #{node.name}")
          end
          template = value_template(node, linear)
          return failure('LINEAR_SOURCE_NODE', "unsupported linear source node #{node.class}") unless template
          instructions << { 'op' => 'value', 'value' => template }
        end
        emit.call({ 'op' => 'scope_exit' })
        completed_paths = normal_paths || [events]
        final_paths = completed_paths.map do |path|
          row = { 'outcome' => outcome, 'events' => path }
          row['exception_class'] = outcome_class if outcome_class
          row
        end
        terminal_paths.each do |path|
          path['events'] << { 'op' => 'scope_exit' } unless path.fetch('events').last&.fetch('op') == 'scope_exit'
        end
        all_paths = exception_paths + terminal_paths + final_paths
        { status: 'TESTED', path: all_paths.last,
          paths: all_paths,
          instructions: instructions, linear_locals: Array(linear_locals).map(&:to_s) }
      rescue StandardError => error
        failure('LINEAR_SOURCE_LOWERING', "#{error.class}: #{error.message}")
      end

      def value_template(node, linear)
        case node
        when Prism::LocalVariableReadNode then { kind: 'local', name: node.name.to_s }
        when Prism::IntegerNode then { kind: 'literal', value: node.value }
        when Prism::StringNode then { kind: 'literal', value: node.unescaped }
        when Prism::TrueNode then { kind: 'literal', value: true }
        when Prism::FalseNode then { kind: 'literal', value: false }
        when Prism::NilNode then { kind: 'literal', value: nil }
        else nil
        end
      end
      private_class_method :value_template

      def loop_backedge_safe?(instructions, condition_name, exit_value)
        walk = lambda do |sequence, assigned|
          states = [[:normal, assigned]]
          sequence.each do |instruction|
            next_states = []
            states.each do |status, current|
              if status != :normal
                next_states << [status, current]
                next
              end
              case instruction.fetch('op')
              when 'assign'
                value = instruction.fetch('value')
                updated = if instruction.fetch('name') == condition_name && value[:kind] == 'literal'
                  value[:value]
                else
                  current
                end
                next_states << [:normal, updated]
              when 'if'
                truthy = walk.call(instruction.fetch('then'), current)
                falsy = walk.call(instruction.fetch('else'), current)
                next_states.concat(truthy + falsy)
              when 'break' then next_states << [:break, current]
              when 'next' then next_states << [:next, current]
              when 'return', 'return_owned' then next_states << [:return, current]
              else next_states << [:normal, current]
              end
            end
            states = next_states
          end
          states
        end
        outcomes = walk.call(instructions, nil)
        backedges = outcomes.select { |status, _value| %i[normal next].include?(status) }
        !backedges.empty? && backedges.all? { |_status, value| value == exit_value }
      end
      private_class_method :loop_backedge_safe?

      def deferred_instructions(instructions)
        Array(instructions).flat_map do |instruction|
          case instruction.fetch('op')
          when 'defer', 'errdefer' then [instruction]
          when 'if' then deferred_instructions(instruction.fetch('then')) + deferred_instructions(instruction.fetch('else'))
          when 'loop' then deferred_instructions(instruction.fetch('body'))
          when 'rescue' then deferred_instructions(instruction.fetch('body')) + deferred_instructions(instruction.fetch('handler'))
          else []
          end
        end
      end
      private_class_method :deferred_instructions

      def callable_operation_summaries(instructions)
        Array(instructions).flat_map do |instruction|
          summaries = []
          if instruction['op'] == 'call' && instruction['block']
            summaries << instruction.dig('block', 'summary')
            summaries.concat(callable_operation_summaries(instruction.dig('block', 'instructions')))
          end
          %w[then else body handler].each do |key|
            summaries.concat(callable_operation_summaries(instruction[key])) if instruction[key].is_a?(Array)
          end
          summaries
        end.compact
      end
      private_class_method :callable_operation_summaries

      def consuming_operation_summaries(instructions)
        Array(instructions).flat_map do |instruction|
          summaries = []
          call = instruction['call'] || instruction[:call]
          summary = call.is_a?(Hash) ? (call['consumption_summary'] || call[:consumption_summary]) : nil
          summaries << summary if summary.is_a?(Hash)
          %w[then else body handler].each do |key|
            summaries.concat(consuming_operation_summaries(instruction[key])) if instruction[key].is_a?(Array)
          end
          summaries.concat(consuming_operation_summaries(instruction.dig('block', 'instructions'))) if
            instruction.dig('block', 'instructions').is_a?(Array)
          summaries
        end
      end
      private_class_method :consuming_operation_summaries

      # A yielded block has its own defer lifetime. Discharge those obligations
      # at block return so the enclosing method cannot mistake the cleanup for
      # a method-scope defer. The source-derived block path still records any
      # explicit move/release before this point.
      def block_scope_events(events, exceptional:)
        output = []
        pending = []
        Array(events).each do |event|
          case event['op']
          when 'acquire', 'scope_exit'
            next
          when 'defer', 'errdefer'
            pending << event
            output << event
          else
            output << event
          end
        end
        pending.reverse_each do |event|
          next if event['op'] == 'errdefer' && !exceptional
          output << { 'op' => 'release', 'name' => event.fetch('name') }
        end
        output
      end
      private_class_method :block_scope_events

      def references_linear_value?(node, linear)
        return false unless node
        return true if node.is_a?(Prism::LocalVariableReadNode) && linear.include?(node.name.to_s)
        node.compact_child_nodes.any? { |child| references_linear_value?(child, linear) }
      end
      private_class_method :references_linear_value?

      def operation_template(node, linear, allowed_operations)
        return nil unless node.is_a?(Prism::CallNode) && node.receiver
        return nil if node.respond_to?(:block_argument) && node.block_argument
        receiver = constant_name(node.receiver)
        return nil unless receiver
        return nil unless allowed_operation_names(allowed_operations).include?("#{receiver}.#{node.name}")
        args = Array(node.arguments&.arguments).map do |argument|
          if argument.is_a?(Prism::CallNode) && %i[move borrow].include?(argument.name)
            name = local_argument(argument)
            next unless name && linear.include?(name)
            { kind: argument.name.to_s, name: name }
          else
            value_template(argument, linear)
          end
        end
        return nil if args.any?(&:nil?)
        { receiver: receiver, method: node.name.to_s, args: args }
      end
      private_class_method :operation_template

      def allowed_operation_names(allowed_operations)
        allowed_operations.is_a?(Hash) ? allowed_operations.keys.map(&:to_s) : Array(allowed_operations).map(&:to_s)
      end
      private_class_method :allowed_operation_names

      def callable_yield_summary(receiver, method, allowed_operations)
        operation_name = "#{receiver}.#{method}"
        return nil unless allowed_operations.is_a?(Hash)
        record = allowed_operations[operation_name] || allowed_operations[operation_name.to_sym]
        return nil unless record.is_a?(Hash)
        source_path = record['source_path'] || record[:source_path]
        target = record['target'] || record[:target]
        return nil unless source_path.is_a?(String) && File.absolute_path(source_path) == source_path && target == operation_name
        return nil unless File.file?(source_path) && !File.symlink?(source_path)
        source = File.binread(source_path)
        parsed = Prism.parse(source)
        return nil unless parsed.success?
        nodes = callable_method_nodes(parsed.value, target)
        return nil unless nodes.one?
        method_node = nodes.first
        return nil unless method_node.parameters.nil? || method_node.parameters.compact_child_nodes.empty?
        body_nodes = method_node.body&.is_a?(Prism::StatementsNode) ? method_node.body.body : [method_node.body].compact
        return nil unless body_nodes.one? && body_nodes.first.is_a?(Prism::YieldNode)
        yield_counts = YieldCounts.analyze(source, target: target, bound: 'once')
        return nil unless yield_counts.fetch('status') == 'TESTED' && yield_counts.fetch('normal_counts') == [1]
        target_owner = target.split('.', 2).first
        { 'operation' => operation_name, 'target' => target, 'receiver_name' => target_owner,
          'singleton' => target.include?('.'),
          'source_path' => File.realpath(source_path), 'source_sha256' => Digest::SHA256.hexdigest(source),
          'definition_line' => method_node.location.start_line,
          'yield_counts' => yield_counts,
          'callable_body_summary' => { 'source_derived' => true, 'shape' => 'single yield',
            'scope' => 'caller block exceptions and nonlocal exits are not summarized as callee effects' } }
      rescue StandardError
        nil
      end
      private_class_method :callable_yield_summary

      # A move may cross a call boundary only when the configured operation
      # maps to a source-pinned method with one required resource parameter
      # and a single direct close call. This deliberately excludes opaque
      # forwarding, storage, branching, and callbacks.
      def consuming_operation_summary(receiver, method, allowed_operations)
        return nil unless allowed_operations.is_a?(Hash)
        operation_name = "#{receiver}.#{method}"
        record = allowed_operations[operation_name] || allowed_operations[operation_name.to_sym]
        return nil unless record.is_a?(Hash) && (record['consumes_linear'] || record[:consumes_linear]) == true
        source_path = record['source_path'] || record[:source_path]
        target = record['target'] || record[:target]
        expected_digest = record['source_sha256'] || record[:source_sha256]
        return nil unless source_path.is_a?(String) && File.absolute_path(source_path) == source_path &&
          target.is_a?(String) && [operation_name, "#{receiver}##{method}"].include?(target) &&
          expected_digest.is_a?(String) && expected_digest.match?(/\A[0-9a-f]{64}\z/)
        return nil if File.symlink?(source_path)
        real_path = File.realpath(source_path)
        return nil unless real_path == source_path && File.file?(real_path)
        source = File.binread(real_path)
        source_digest = Digest::SHA256.hexdigest(source)
        return nil unless source_digest == expected_digest
        parsed = Prism.parse(source)
        return nil unless parsed.success?
        nodes = callable_method_nodes(parsed.value, target)
        return nil unless nodes.one?
        method_node = nodes.first
        parameters = method_node.parameters
        required = parameters&.requireds || []
        return nil unless required.length == 1 && parameters.optionals.empty? && parameters.rest.nil? &&
          parameters.posts.empty? && parameters.keywords.empty? && parameters.keyword_rest.nil? && parameters.block.nil?
        parameter = required.first
        return nil unless parameter.is_a?(Prism::RequiredParameterNode)
        body = method_node.body
        return nil unless body.is_a?(Prism::StatementsNode) && body.body.length == 1
        call = body.body.first
        return nil unless call.is_a?(Prism::CallNode) && call.name == :close && call.arguments.nil? && !call.block &&
          call.receiver.is_a?(Prism::LocalVariableReadNode) && call.receiver.name == parameter.name
        owner, separator, = target.match(/\A(.*?)([.#])[^.#]+\z/)&.captures
        return nil unless owner && separator
        { 'target' => target, 'receiver_name' => owner, 'method' => method.to_s,
          'singleton' => separator == '.', 'parameter_name' => parameter.name.to_s,
          'source_path' => real_path, 'source_sha256' => source_digest,
          'definition_line' => method_node.location.start_line }
      rescue StandardError
        nil
      end
      private_class_method :consuming_operation_summary

      def callable_method_nodes(root, target)
        match = target.to_s.match(/\A(?:(.*?)([.#]))?([^.#]+)\z/)
        return [] unless match
        owner, separator, name = match.captures
        rows = []
        walk = lambda do |node, namespace|
          return unless node.is_a?(Prism::Node)
          if node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
            part = constant_name(node.constant_path)
            walk.call(node.body, [namespace, part].reject(&:empty?).join('::')) if node.body
            return
          end
          if node.is_a?(Prism::DefNode) && node.name.to_s == name && (owner.nil? || namespace == owner)
            singleton = node.receiver.is_a?(Prism::SelfNode)
            rows << node if separator.nil? || (separator == '.' ? singleton : !singleton)
          end
          node.child_nodes.compact.each { |child| walk.call(child, namespace) }
        end
        walk.call(root, '')
        rows
      end
      private_class_method :callable_method_nodes

      def local_argument(node)
        args = node.arguments&.arguments || []
        return args.first.name.to_s if args.one? && args.first.is_a?(Prism::LocalVariableReadNode)
        return args.first.name.to_s if args.one? && args.first.is_a?(Prism::CallNode) && args.first.receiver.nil? && args.first.arguments.nil?
        return node.name.to_s if args.empty? && node.receiver.nil? && node.call_operator_loc.nil?
        nil
      end
      private_class_method :local_argument

      def constant_name(node)
        case node
        when Prism::ConstantReadNode then node.name.to_s
        when Prism::ConstantPathNode
          parent = constant_name(node.parent)
          parent && "#{parent}::#{node.name}"
        end
      end
      private_class_method :constant_name

      def one_method(source)
        lines = source.lines
        return [nil, nil] unless Frontend::Source.version_marker(source)&.dig(:version) == '2.0'
        headers = lines.each_index.select { |index| lines[index].match?(/\A\s*verified\s+def\s+/) }
        return [nil, nil] unless headers.one?
        start = headers.first
        indent = lines[start][/\A\s*/]
        header = lines[start].match(/\A\s*verified\s+def\s+([a-z_]\w*)\((.*?)\)\s*->\s*[A-Z]\w*\s*\z/)
        return [nil, nil] unless header
        finish = ((start + 1)...lines.length).find { |index| lines[index].match?(/\A#{Regexp.escape(indent)}end\s*\z/) }
        return [nil, nil] unless finish
        return [nil, nil] unless lines[0...start].all? { |line| line.strip.empty? || line.lstrip.start_with?('#') }
        return [nil, nil] unless lines[(finish + 1)..].to_a.all? { |line| line.strip.empty? || line.lstrip.start_with?('#') }
        params = split_parameters(header[2])
        return [nil, nil] unless params
        parsed_params = params.map { |text| text.match(/\A\s*([a-z_]\w*)\s*:\s*(.+?)\s*\z/) }
        return [nil, nil] unless parsed_params.all?
        names = parsed_params.map { |match| match[1] }
        return [nil, nil] unless names.uniq.length == names.length
        linear = parsed_params.filter_map do |match|
          # A Result/Option containing a linear payload is itself treated as
          # linear until the analyzer can prove a variant-specific extraction.
          match[1] if match[2].match?(/\Alinear\s+[A-Z]\w*\z/) || match[2].match?(/\blinear\s+[A-Z]\w*/)
        end
        result_locals = parsed_params.filter_map do |match|
          match[1] if match[2].match?(/\AResult\s*\[/)
        end
        body_lines = lines[(start + 1)...finish]
        yield_rows = body_lines.filter_map do |line|
          match = line.match(/\A\s*yields\s+(once|at_most_once|many)\s*(?:#.*)?\z/)
          match && match[1]
        end
        invalid_yield_rows = body_lines.any? do |line|
          line.match?(/\A\s*yields\b/) && !line.match?(/\A\s*yields\s+(?:once|at_most_once|many)\s*(?:#.*)?\z/)
        end
        return [nil, nil] if yield_rows.length > 1 || invalid_yield_rows
        body = body_lines.reject do |line|
          line.strip.empty? || line.lstrip.start_with?('#') ||
            line.match?(/\A\s*(?:requires|ensures|fails|ensures_on|pure|modifies|yields)\b/)
        end.join
        [{ name: header[1], params: linear.map { |name| { name: name, linear: true } }, local_names: names,
          result_locals: result_locals, yield_bound: yield_rows.first }, body]
      end
      private_class_method :one_method

      def split_parameters(text)
        parts = []
        start = 0
        depth = 0
        text.to_s.each_char.with_index do |char, index|
          depth += 1 if char == '['
          depth -= 1 if char == ']'
          return nil if depth.negative?
          if char == ',' && depth.zero?
            parts << text[start...index].strip
            start = index + 1
          end
        end
        return nil unless depth.zero?
        remainder = text[start..].to_s.strip
        parts << remainder unless remainder.empty?
        parts.empty? && text.to_s.strip.empty? ? [] : parts
      end
      private_class_method :split_parameters

      def analyze_source(source, target: nil, allowed_operations: [])
        header, body = one_method(source.to_s)
        return unknown('LINEAR_SOURCE_METHOD', 'expected exactly one supported verified method') unless header
        return unknown('LINEAR_SOURCE_TARGET', 'requested resource method does not match source') if target && target.to_s != header[:name]
        yield_summary = nil
        ruby_probe = "def #{header[:name]}(#{header[:local_names].join(', ')});\n#{body}\nend\n"
        if header[:yield_bound]
          yield_summary = YieldCounts.analyze(ruby_probe, target: header[:name], bound: header[:yield_bound])
          return refuted_source('YIELD_BOUND_VIOLATION', 'source yield count contradicts its declared cardinality', source, header[:name]) if
            yield_summary.fetch('status') == 'REFUTED'
          return unknown('YIELD_CARDINALITY_UNPROVED', 'source yield count is not established', source: source) unless
            yield_summary.fetch('status') == 'TESTED'
        elsif contains_yield_node?(body)
          return unknown('YIELD_BOUND_MISSING', 'source yield requires a verified once/at_most_once/many row', source: source)
        end
        if yield_summary && header[:local_names].include?(BLOCK_BINDING)
          return unknown('YIELD_BINDING_COLLISION', 'source parameter collides with the internal runtime block binding', source: source)
        end
        lowered = lower(body, linear_locals: header[:params].map { |param| param[:name] }, local_names: header[:local_names],
                        allowed_operations: allowed_operations, result_locals: header[:result_locals],
                        yield_bound: header[:yield_bound])
        if lowered[:status] == 'REFUTED'
          return { 'schema' => 1, 'status' => 'REFUTED', 'complete' => true, 'source_derived' => true,
            'source_digest' => Digest::SHA256.hexdigest(source.to_s.b),
            'target' => header[:name], 'errors' => [{ 'code' => lowered.fetch(:code), 'message' => lowered.fetch(:message) }] }
        end
        return unknown(lowered[:code], lowered[:message], source: source) unless lowered[:status] == 'TESTED'
        callable_summaries = callable_operation_summaries(lowered.fetch(:instructions))
        consuming_summaries = consuming_operation_summaries(lowered.fetch(:instructions))
        block_scope = if yield_summary
          'yield cardinality checked; caller block effects are not attributed or proven'
        elsif callable_summaries.any?
          'yielding callable body is source-bound; effects of allowlisted operations in the caller block remain unproven'
        end
        Services.analyze('resource_paths' => lowered.fetch(:paths)).merge(
          'source_derived' => true, 'source_digest' => Digest::SHA256.hexdigest(source.to_s.b),
          'target' => header[:name], 'runtime_program' => lowered[:instructions], 'parameters' => header[:local_names],
          'linear_locals' => lowered[:linear_locals],
          'yield_count_summary' => yield_summary,
          'callable_operation_summaries' => callable_summaries,
          'consuming_operation_summaries' => consuming_summaries,
          'consumption_scope' => consuming_summaries.empty? ? nil :
            'source-bound direct close is checked; the resource close method remains an external ownership boundary',
          'block_effect_scope' => block_scope
        )
      rescue StandardError => error
        unknown('LINEAR_SOURCE_ANALYSIS', "#{error.class}: #{error.message}")
      end

      def analyze_file(path, allowed_operations: [])
        return unknown('LINEAR_SOURCE_PATH', 'linear resource source must be a .rbv file') unless File.extname(path) == '.rbv'
        source = File.binread(path)
        return unknown('LINEAR_SOURCE_DIALECT', 'linear resources require RubyVow 2.0') unless Frontend::Source.version_marker(source)&.dig(:version) == '2.0'
        analyze_source(source, allowed_operations: allowed_operations)
      rescue Errno::ENOENT => error
        unknown('LINEAR_SOURCE_PATH', error.message)
      end

      def unknown(code, message, source: nil)
        { 'schema' => 1, 'status' => 'UNKNOWN', 'complete' => false, 'source_derived' => !source.nil?,
          'source_digest' => source && Digest::SHA256.hexdigest(source.to_s.b),
          'errors' => [{ 'code' => code, 'message' => message }] }
      end
      private_class_method :unknown

      def refuted_source(code, message, source, target)
        { 'schema' => 1, 'status' => 'REFUTED', 'complete' => true, 'source_derived' => true,
          'source_digest' => Digest::SHA256.hexdigest(source.to_s.b), 'target' => target,
          'errors' => [{ 'code' => code, 'message' => message }] }
      end
      private_class_method :refuted_source

      def contains_yield_node?(source)
        parsed = Prism.parse(source.to_s)
        return true unless parsed.success?
        found = false
        visit = lambda do |node|
          return unless node.is_a?(Prism::Node)
          found = true if node.is_a?(Prism::YieldNode)
          node.compact_child_nodes.each { |child| visit.call(child) }
        end
        visit.call(parsed.value)
        found
      end
      private_class_method :contains_yield_node?

      def failure(code, message)
        { status: 'UNKNOWN', code: code, message: message }
      end
      private_class_method :failure

      def refutation(code, message)
        { status: 'REFUTED', code: code, message: message }
      end
      private_class_method :refutation
    end
  end
end
