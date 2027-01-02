# frozen_string_literal: true

require "digest"
require "prism"
require_relative "../ir/expression"
require_relative "../ir/ruby_flow"
require_relative "../build"
require_relative "../verification/z3"

module RubyVow
  module Analysis
    # Producer-side call-site obligations. The independent checker has its own
    # Prism walk and reconstructs every expected site without consuming these rows.
    class CallPreconditions
      PRIMITIVE_CALLS = %w[
        abs size length to_i to_s nil? positive? negative? even? odd? min max
        first last empty? include? fetch keys values each map select reject find raise fail throw
      ].freeze
      OPERATORS = %w[+ - * / % ** == != < <= > >= <=> === =~ !~ [] []= ! ~ +@ -@ && || & | ^ << >>].freeze

      def initialize(methods:, source:, source_digest:)
        @methods = Array(methods)
        @source = source.to_s
        @ruby_source = if Prism.parse(@source).success?
                         @source
                       else
                         Build.erase('call-preconditions.rbv', @source, 'call-preconditions.rb').first
                       end
        @source_digest = source_digest
        @static_flow_cache = {}
        @static_flow_consumed = Hash.new { |hash, key| hash[key] = Hash.new(0) }
      end

      def run
        eligible = @methods.select { |method| %w[verified total].include?(method[:mode]) }
        by_target = eligible.to_h { |method| [method[:target].to_s, method] }
        eligible.flat_map do |caller|
          call_sites(caller).filter_map do |site|
            build_obligation(caller, site, by_target)
          end
        end
      rescue StandardError => error
        [{ id: "call_preconditions:inventory", claim: "source call preconditions are replayable",
          status: "UNKNOWN", scope: "source", requested_scope: "source", backend: "none", assurance: "unknown",
          basis: nil, axioms: [], assumptions: [], trusted_components: [], dependency_ids: [],
          source_digest: @source_digest, spec_digest: nil, artifact_digest: nil, evidence: nil,
          counterexample: nil, reason_codes: ["CALL_PRECONDITION_INVENTORY_FAILED", error.class.to_s] }]
      end

      private

      def call_sites(method)
        body = method[:body].to_s
        parsed = Prism.parse(body)
        return [] unless parsed.success?
        sites = []
        visit = lambda do |node, block_depth = 0|
          return unless node.respond_to?(:type)
          if node.is_a?(Prism::CallNode) && !OPERATORS.include?(node.name.to_s) &&
             !local_parameter_reference?(node, method)
            offset = source_offset_for_node(method, node)
            sites << { node: node, offset: offset, block_depth: block_depth, root: parsed.value } if offset
          end
          next_depth = block_depth + (node.is_a?(Prism::BlockNode) || node.is_a?(Prism::LambdaNode) ? 1 : 0)
          node.compact_child_nodes.each { |child| visit.call(child, next_depth) } if node.respond_to?(:compact_child_nodes)
        end
        visit.call(parsed.value)
        sites.sort_by { |site| site.fetch(:offset) }
      end

      def source_offset_for_node(method, node)
        line_number = method[:body_line].to_i + node.location.start_line.to_i - 1
        return nil if line_number < 1
        source_lines = @source.lines
        line = source_lines[line_number - 1]
        return nil unless line
        body_line = method[:body].to_s.lines[node.location.start_line.to_i - 1].to_s
        body_indent = body_line[/\A[ \t]*/].to_s.bytesize
        source_indent = line[/\A[ \t]*/].to_s.bytesize
        expected_column = [source_indent + node.location.start_column.to_i - body_indent, 0].max
        return nil if expected_column > line.b.bytesize
        source_lines.take(line_number - 1).join.bytesize + expected_column
      end

      def local_parameter_reference?(node, method)
        node.receiver.nil? && node.arguments.nil? && node.opening_loc.nil? &&
          Array(method[:params]).any? { |parameter| parameter[:name].to_s == node.name.to_s }
      end

      def build_obligation(caller, site, by_target)
        node = site.fetch(:node)
        callee_target = resolve_target(caller, node)
        callee = callee_target && by_target[callee_target]
        return nil if !callee && PRIMITIVE_CALLS.include?(node.name.to_s)
        return nil if !callee && statically_inlined_helper_call?(caller, node)
        display_target = callee_target || unresolved_target(caller, node)
        id = "#{caller[:target]}:call_precondition@#{site.fetch(:offset)}:#{display_target}"
        args = Array(node.arguments&.arguments)
        arg_sources = args.map { |argument| argument.location.slice.to_s.force_encoding(Encoding::UTF_8).strip }
        call_material = { caller: caller[:target], site: site.fetch(:offset), callee: display_target,
          arguments: arg_sources, caller_requires: requires(caller), callee_requires: callee ? requires(callee) : [] }
        spec_digest = Digest::SHA256.hexdigest(JSON.generate(call_material))
        base = { id: id, claim: "call #{display_target} satisfies its declared preconditions",
          scope: "ir", requested_scope: "ir", basis: nil, axioms: [], assumptions: [],
          trusted_components: [], dependency_ids: [], source_digest: @source_digest,
          spec_digest: spec_digest, artifact_digest: nil, counterexample: nil }
        unless callee
          return base.merge(status: "UNKNOWN", backend: "none", assurance: "unknown", evidence: nil,
            reason_codes: ["CALL_TARGET_UNRESOLVED"])
        end
        checked = prove_call(caller, callee, args, site)
        call_material[:entry_domain_z3] = checked[:entry_domain] if checked.key?(:entry_domain)
        if checked[:status] == :unsat
          base.merge(status: "SMT_VALID", backend: "z3", assurance: "solver_validated", basis: "relative_to_tcb",
            trusted_components: ["Prism", "RubyVow integer IR", "Z3", "CRuby"],
            evidence: call_material.merge(z3: checked[:detail]), reason_codes: [])
        else
          base.merge(status: "UNKNOWN", backend: "none", assurance: "unknown",
            evidence: call_material.merge(z3: checked[:detail]),
          reason_codes: checked[:reason_code] ? [checked[:reason_code]] :
            [checked[:status] == :sat ? "CALL_PRECONDITION_NOT_ESTABLISHED" : "CALL_PRECONDITION_SOLVER_UNKNOWN"])
        end
      end

      # A same-class helper with no verified contract is covered by the
      # source-bound static expansion consumed by RubyFlow/K. Suppress an
      # unresolved call-precondition row only when the complete caller body
      # successfully lowers through that restricted inliner.
      def statically_inlined_helper_call?(caller, node)
        owner, separator = owner_and_separator(caller[:target].to_s)
        return false unless separator == '.' && node.receiver.is_a?(Prism::ConstantReadNode) &&
          node.receiver.name.to_s == owner && node.call_operator_loc&.slice == '.' && !node.block
        caller_body = Prism.parse(caller[:body].to_s)
        body_nodes = caller_body.value&.statements&.body || []
        return false unless caller_body.success? && body_nodes.length == 1 &&
          body_nodes.first.location.start_offset == node.location.start_offset &&
          body_nodes.first.location.length == node.location.length
        target = caller[:target].to_s
        flow = @static_flow_cache.fetch(target) do
          @static_flow_cache[target] = begin
            IR::RubyFlow.from_source(@ruby_source, target)
          rescue IR::ParseError, StandardError
            false
          end
        end
        return false unless flow
        source = node.location.slice.to_s
        key = [node.name.to_s, source]
        matches = flow.inlined_static_calls.count do |item|
          item.fetch(:name) == key[0] && item.fetch(:source) == key[1]
        end
        return false if @static_flow_consumed[target][key] >= matches
        @static_flow_consumed[target][key] += 1
        true
      end

      def resolve_target(caller, node)
        name = node.name.to_s
        owner, separator = owner_and_separator(caller[:target].to_s)
        receiver = node.receiver
        if receiver.nil? || receiver.is_a?(Prism::SelfNode)
          [owner, separator, name].join
        elsif receiver.is_a?(Prism::ConstantReadNode) || receiver.is_a?(Prism::ConstantPathNode)
          [receiver.location.slice.to_s, ".", name].join
        end
      rescue StandardError
        nil
      end

      def owner_and_separator(target)
        match = target.match(/\A(.*)([.#])[^.#]+\z/)
        match ? [match[1], match[2]] : ["", "."]
      end

      def unresolved_target(caller, node)
        receiver = node.receiver && node.receiver.location.slice.to_s
        [caller[:target], receiver, node.name.to_s].compact.join(".")
      end

      def requires(method)
        Array(method[:clauses]).select { |clause| clause[:kind] == "requires" }
          .map { |clause| clause[:text].to_s.force_encoding(Encoding::UTF_8) }
      end

      def prove_call(caller, callee, args, site)
        caller_params = Array(caller[:params])
        callee_params = Array(callee[:params])
        return { status: :unknown, detail: "call arity or parameter types are unsupported" } unless
          args.length == callee_params.length && caller_params.all? { |parameter| parameter[:type] == "Integer" } &&
          callee_params.all? { |parameter| parameter[:type] == "Integer" }
        substitutions = {}
        callee_params.zip(args).each do |parameter, argument|
          argument_name = local_argument_name(argument, caller_params)
          return { status: :unknown, detail: "call argument is outside the supported scalar subset" } unless argument_name
          substitutions[parameter[:name].to_s] = argument_name
        end
        return { status: :unknown, detail: "call is nested in a block or lambda" } unless
          site.fetch(:block_depth).zero? && site.fetch(:node).block.nil?
        caller_names = caller_params.map { |item| item[:name].to_s }
        writes = []
        loops = []
        write_scan = lambda do |node|
          return unless node.respond_to?(:type)
          type = node.type.to_s
          if node.is_a?(Prism::WhileNode) || node.is_a?(Prism::UntilNode) || node.is_a?(Prism::ForNode)
            loops << [node.location.start_offset, node.location.end_offset]
          end
          local_write = (type.start_with?("local_variable_") && type.include?("write")) ||
            node.is_a?(Prism::LocalVariableTargetNode)
          if local_write && node.respond_to?(:name) && caller_names.include?(node.name.to_s)
            writes << [node.name.to_s, node.location.start_offset, node.location.end_offset]
          end
          node.compact_child_nodes.each { |child| write_scan.call(child) } if node.respond_to?(:compact_child_nodes)
        end
        write_scan.call(site.fetch(:root))
        call_offset = site.fetch(:node).location.start_offset
        return { status: :unknown, detail: "CALLER_BINDING_REASSIGNED", reason_code: "CALLER_BINDING_REASSIGNED" } if
          writes.any? { |_name, start_offset, _end_offset| start_offset < call_offset }
        loop_range = loops.find { |start_offset, end_offset| call_offset >= start_offset && call_offset <= end_offset }
        return { status: :unknown, detail: "CALLER_BINDING_LOOP_CARRIED", reason_code: "CALLER_BINDING_LOOP_CARRIED" } if
          loop_range && writes.any? { |_name, start_offset, end_offset| start_offset >= loop_range[0] && end_offset <= loop_range[1] }
        preconditions = requires(caller)
        callee_requirements = requires(callee).map do |text|
          text.gsub(/\b[a-z_]\w*\b/) { |name| substitutions.fetch(name, name) }
        end
        pre = IR::Expression.new(preconditions.empty? ? "true" : preconditions.map { |text| "(#{text})" }.join(" && "))
        declarations = caller_params.map { |parameter| "(declare-const #{parameter[:name]} Int)" }.join("\n")
        solver = Verification::Z3.new
        entry_domain = solver.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{pre.smt})")
        return { status: :unknown, detail: "caller entry domain is not independently satisfiable: #{entry_domain[:status]}",
          entry_domain: entry_domain[:detail] } unless entry_domain[:status] == :sat
        post = IR::Expression.new(callee_requirements.empty? ? "true" : callee_requirements.map { |text| "(#{text})" }.join(" && "))
        implication = solver.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{pre.smt})\n(assert (not #{post.smt}))")
        implication.merge(entry_domain: entry_domain[:detail])
      rescue IR::ParseError, ArgumentError => error
        { status: :unknown, detail: "unsupported call contract: #{error.class}" }
      end

      def local_argument_name(argument, caller_params)
        name = if argument.is_a?(Prism::LocalVariableReadNode) && argument.depth.zero?
                 argument.name.to_s
               elsif argument.is_a?(Prism::CallNode) && argument.receiver.nil? && argument.arguments.nil? && argument.opening_loc.nil?
                 argument.name.to_s
               end
        name if caller_params.any? { |parameter| parameter[:name].to_s == name }
      end
    end
  end
end
