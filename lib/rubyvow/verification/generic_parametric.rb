# frozen_string_literal: true

require 'digest'
require 'prism'
require_relative 'lean'

module RubyVow
  module Verification
    # Kernel-checks a deliberately small polymorphic projection fragment.
    # The accepted body is a parameter read and every postcondition says that
    # the result equals that same parameter for every value of the type.
    class GenericParametric
      def check(method:, source_digest:)
        return [] unless method.is_a?(Hash) && Array(method[:type_parameters]).any?
        parameters = Array(method[:type_parameters])
        return unsupported(method, source_digest, 'GENERIC_PARAMETRIC_CONSTRAINT_UNSUPPORTED') unless
          parameters.length == 1 && parameters.first[:constraint].nil?
        variable = parameters.first[:name].to_s
        args = Array(method[:params])
        return unsupported(method, source_digest, 'GENERIC_PARAMETRIC_TYPE_MISMATCH') unless
          !args.empty? && args.all? { |parameter| parameter[:type].to_s == variable } && method[:return_type].to_s == variable
        clauses = Array(method[:clauses])
        return unsupported(method, source_digest, 'GENERIC_PARAMETRIC_PURITY_REQUIRED') unless clauses.any? { |clause| clause[:kind] == 'pure' }
        return unsupported(method, source_digest, 'GENERIC_PARAMETRIC_CONTRACT_UNSUPPORTED') unless
          clauses.all? { |clause| %w[pure requires ensures].include?(clause[:kind]) } &&
          clauses.select { |clause| clause[:kind] == 'requires' }.all? { |clause| clause[:text].to_s.strip == 'true' }
        projection = Prism.parse(method[:body].to_s)
        return unsupported(method, source_digest, 'GENERIC_PARAMETRIC_BODY_UNSUPPORTED') unless
          projection.success? && projection.value.statements.body.length == 1 &&
          bare_name(projection.value.statements.body.first)
        projected_name = projection.value.statements.body.first.name.to_s
        return unsupported(method, source_digest, 'GENERIC_PARAMETRIC_PROJECTION_UNDECLARED') unless args.any? { |parameter| parameter[:name].to_s == projected_name }
        ensures = clauses.select { |clause| clause[:kind] == 'ensures' }
        return unsupported(method, source_digest, 'GENERIC_PARAMETRIC_POSTCONDITION_MISSING') if ensures.empty?
        parsed_posts = ensures.map { |clause| Prism.parse(clause[:text].to_s) }
        return unsupported(method, source_digest, 'GENERIC_PARAMETRIC_POSTCONDITION_UNSUPPORTED') unless
          parsed_posts.all? do |parsed|
            parsed.success? && parsed.value.statements.body.length == 1 &&
              equality_projection?(parsed.value.statements.body.first, projected_name)
          end

        lean_source = proof_source(args, projected_name, ensures.length)
        lean = Lean.new.check(lean_source)
        return unsupported(method, source_digest, 'GENERIC_PARAMETRIC_KERNEL_REPLAY_FAILED') unless lean[:valid]
        ensures.each_with_index.map do |clause, index|
          { id: "#{method[:target]}:ensures:#{index + 1}[parametric]",
            claim: "for all #{variable}, result == #{projected_name}", status: 'PROVED',
            scope: 'generic parametric', requested_scope: 'generic parametric', backend: 'lean',
            assurance: 'kernel_checked', basis: 'relative_to_tcb', axioms: lean[:used_axioms] || [],
            assumptions: [], trusted_components: ['Prism parser', 'RubyVow polymorphic projection checker', 'Lean kernel'],
            dependency_ids: [], source_digest: source_digest,
            artifact_digest: Digest::SHA256.hexdigest(lean_source.b),
            evidence: { lean_source: lean_source, lean_valid: true, used_axioms: lean[:used_axioms] || [],
              approved_axiom_types: lean[:approved_axiom_types] || {}, projection: projected_name,
              type_variable: variable, postcondition: clause[:text] },
            counterexample: nil, reason_codes: [] }
        end
      end

      private

      def equality_projection?(node, projected_name)
        return false unless node.is_a?(Prism::CallNode) && node.name == :== && node.receiver && node.arguments&.arguments&.length == 1 && node.block.nil?
        left = node.receiver
        right = node.arguments.arguments.first
        result_left = bare_name(left) == "result"
        result_right = bare_name(right) == "result"
        projection_left = bare_name(left) == projected_name
        projection_right = bare_name(right) == projected_name
        (result_left && projection_right) || (result_right && projection_left)
      end

      def bare_name(node)
        return node.name.to_s if node.is_a?(Prism::LocalVariableReadNode)
        return node.name.to_s if node.is_a?(Prism::CallNode) && node.receiver.nil? && node.arguments.nil? &&
          node.opening_loc.nil? && node.block.nil?
        nil
      end

      def proof_source(parameters, projected_name, count)
        names = parameters.map { |parameter| parameter[:name].to_s }
        return nil unless names.all? { |name| name.match?(/\A[a-z_]\w*\z/) }
        binders = names.map { |name| "(#{name} : α)" }.join(' ')
        declarations = (1..count).map do |index|
          "theorem rubyvow_generic_post_#{index} {α : Type u} #{binders} (hpre : True) : #{projected_name} = #{projected_name} := by rfl"
        end
        "universe u\n" + declarations.join("\n") + "\n"
      end

      def unsupported(method, source_digest, code)
        variable = Array(method[:type_parameters]).first&.dig(:name).to_s
        id = variable.empty? ? "#{method[:target]}:generic_parametric" : "#{method[:target]}[#{variable}]:generic_parametric"
        [{ id: id, claim: 'generic projection is valid for every type and input',
          status: 'UNKNOWN', scope: 'generic parametric', requested_scope: 'generic parametric', backend: 'none',
          assurance: 'unknown', basis: nil, axioms: [], assumptions: [], trusted_components: [], dependency_ids: [],
          source_digest: source_digest, artifact_digest: nil, evidence: nil, counterexample: nil, reason_codes: [code] }]
      end
    end
  end
end
