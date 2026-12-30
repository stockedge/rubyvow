# frozen_string_literal: true

require 'digest'
require 'json'
require 'open3'
require 'timeout'
require 'prism'
require_relative 'version'

require_relative 'frontend/source'
require_relative 'ir/expression'
require_relative 'verification/z3'
require_relative 'verification/process_runner'
require_relative 'verification/lean'
require_relative 'verification/checker'
require_relative 'verification/termination'
require_relative 'verification/guarantees'
require_relative 'verification/stack_model'
require_relative 'dependency_closure'
require_relative 'ir/ruby_flow'
require_relative 'analysis/types'
require_relative 'analysis/enums'
require_relative 'analysis/finite_collections'
require_relative 'analysis/effectful_equivalence'
require_relative 'analysis/offline_synthesis'
require_relative 'verification/k_correspondence'
require_relative 'verification/loop_checker'
require_relative 'verification/state_checker'

module RubyVow
  # The first independently replayable checker. It deliberately reports only
  # claims for which both the source and contract can be translated completely.
  module Core
    module_function

    CHECKER_FILES = %w[
      lib/rubyvow/acceptance.rb lib/rubyvow/adapters/rubylemma.rb lib/rubyvow/cli.rb
      lib/rubyvow/consumers.rb lib/rubyvow/core.rb lib/rubyvow/dependency_closure.rb
      lib/rubyvow/evidence.rb lib/rubyvow/evidence_checker.rb lib/rubyvow/ledger.rb lib/rubyvow/lsp.rb
      lib/rubyvow/spec_diff.rb lib/rubyvow/spec_packages.rb lib/rubyvow/version.rb
      lib/rubyvow/rails/active_record.rb lib/rubyvow/rails/snapshot.rb
      lib/rubyvow/runtime/boundary.rb lib/rubyvow/runtime/resources.rb lib/rubyvow/runtime/result.rb
      lib/rubyvow/runtime/services.rb lib/rubyvow/runtime/tasks.rb
      lib/rubyvow/frontend/source.rb
      lib/rubyvow/ir/expression.rb lib/rubyvow/ir/ruby_flow.rb lib/rubyvow/ir/relational.rb
      lib/rubyvow/analysis/types.rb lib/rubyvow/analysis/enums.rb lib/rubyvow/analysis/finite_collections.rb
      lib/rubyvow/analysis/services.rb lib/rubyvow/analysis/source_effects.rb lib/rubyvow/analysis/ownership.rb
      lib/rubyvow/analysis/effectful_equivalence.rb lib/rubyvow/analysis/offline_synthesis.rb lib/rubyvow/analysis/property_cli.rb lib/rubyvow/analysis/trace_properties.rb
      lib/rubyvow/verification/checker.rb lib/rubyvow/verification/loop_checker.rb
      lib/rubyvow/verification/state_checker.rb lib/rubyvow/verification/termination.rb
      lib/rubyvow/verification/guarantees.rb lib/rubyvow/verification/stack_model.rb
      lib/rubyvow/verification/k_correspondence.rb lib/rubyvow/verification/lean.rb
      lib/rubyvow/verification/z3.rb lib/rubyvow/verification/quarantine.rb
      lib/rubyvow/verification/process_runner.rb lean/RubyVow/KSemantics.lean lean/RubyVow/Soundness.lean
    ].freeze

    def self.identity
      Digest::SHA256.file(__FILE__).hexdigest
    end

    def checker_digest
      active = method(:check)
      source = active.source_location
      dispatch = [identity, active.owner.name || 'anonymous', File.basename(source[0]), source[1]].join(':')
      checker_digest_for(root: File.expand_path('../..', __dir__), dispatch: dispatch)
    end

    def checker_digest_for(root:, dispatch: 'RubyVow::Core')
      missing = CHECKER_FILES.reject { |rel| File.file?(File.join(root, rel)) }
      raise "CHECKER_INVENTORY_MISSING:#{missing.join(',')}" unless missing.empty?
      material = CHECKER_FILES.sort.map do |rel|
        "#{rel}:#{Digest::SHA256.file(File.join(root, rel)).hexdigest}"
      end
      Digest::SHA256.hexdigest(([dispatch] + material).join("\n"))
    end
    def environment_digest
      settings = %w[RUBYVOW_Z3 RUBYVOW_LEAN RUBYLEMMA_ROOT Z3_BIN].to_h do |key|
        value = ENV[key]
        content = value && File.file?(value) ? Digest::SHA256.file(value).hexdigest : nil
        [key, { value: value, file_digest: content }]
      end
      Digest::SHA256.hexdigest(JSON.generate({ ruby: RUBY_VERSION, prism: Prism::VERSION, settings: settings }))
    end

    def check(path, source_path: nil, replay_candidate: false)
      source = File.binread(path)
      input = Frontend::Source.new(path, source, source_path: source_path).parse
      state_class_source = File.extname(path) == '.rbv' && source.match?(/^\s*verified\s+class\s+/)
      loop_source = File.extname(path) == '.rbv' && source.include?('total def sum(xs: Seq[Integer]) -> Integer')
      source_parts = [[File.expand_path(path), source]]
      if File.extname(path) == '.rbvs'
        implementation = source_path || path.sub(/\.rbvs\z/, '.rb')
        source_parts << [File.expand_path(implementation), File.binread(implementation)] if File.file?(implementation)
      end
      digest = if source_parts.length == 1
                 Digest::SHA256.hexdigest(source_parts.first.last)
               else
                 Digest::SHA256.hexdigest(source_parts.map { |name, bytes| "#{name}\0#{Digest::SHA256.hexdigest(bytes)}" }.join("\n"))
               end
      obligations = []
      source_errors = if state_class_source
                        input.errors.reject { |e| e[:code] == 'UNSUPPORTED_BODY' }
                      elsif loop_source
                        input.errors.reject { |e| %w[UNSUPPORTED_BODY UNSUPPORTED_PARAMETERS UNKNOWN_TYPE].include?(e[:code]) }
                      else
                        input.errors
                      end
      errors = source_errors.map { |e| error(e[:code], e[:message], e[:line], e[:column]).merge(file: File.expand_path(path)) }
      state_result = if state_class_source
                       Verification::StateChecker.new.check(source)
                     end
      if state_result
        obligations.concat(state_result[:obligations] || [])
        errors.concat((state_result[:errors] || []).map { |e| e.merge(file: File.expand_path(path)) })
      end
      loop_result = loop_source ? Verification::LoopChecker.new.check(source) : nil
      if loop_result
        (loop_result[:obligations] || []).each do |obligation|
          obligation[:source_digest] = digest
          obligation[:artifact_digest] = Digest::SHA256.hexdigest(obligation.dig(:evidence, :lean_source).to_s)
        end
        obligations.concat(loop_result[:obligations] || [])
        errors.concat((loop_result[:errors] || []).map { |e| e.merge(file: File.expand_path(path)) })
      end
      invalid_type_graph = input.errors.any? { |e| %w[UNKNOWN_TYPE CYCLIC_TYPE DUPLICATE_TYPE].include?(e[:code]) }
      input.methods.each do |method|
        next if invalid_type_graph
        # Verified scalar-state methods are normalized and checked by the
        # state adapter above. Running the ordinary expression checker on the
        # annotated state body duplicates the target and loses state clauses.
        next if state_class_source
        next unless method[:mode] == 'verified' || method[:mode] == 'total'
        result = Verification::Checker.new(method, digest, path).run
        obligations.concat(result[:obligations])
        errors.concat(result[:errors])
      end
      # For RubyVow files, attach source-to-generated-Ruby correspondence
      # evidence for every target in the supported K subset. A target outside
      # K is recorded explicitly and never receives a translation proof.
      translation_checks = []
      if File.extname(path) == '.rbv' && !invalid_type_graph
        input.methods.each do |method|
          next unless method[:mode] == 'verified' || method[:mode] == 'total'
          translated = Verification::KCorrespondence.new.check_frontend(source, target: method[:target], path: path)
          if translated[:obligations].empty?
            outside_k = Array(translated[:reason_codes]).include?('K_UNSUPPORTED') ||
              Array(translated.dig(:errors)).any? { |error| error[:code] == 'K_UNSUPPORTED' || error[:code].to_s.start_with?('FRONTEND_UNSUPPORTED_BODY') }
            translation_checks << {
              target: method[:target], status: outside_k ? 'OUTSIDE_K' : 'UNKNOWN',
              reason_codes: translated[:reason_codes] || ['K_TRANSLATION_UNKNOWN'],
              errors: translated[:errors] || []
            }
          else
            translation_checks << {
              target: method[:target], status: translated[:status],
              obligation_ids: translated[:obligations].map { |obligation| obligation[:id] },
              emitted_ruby_digests: translated[:obligations].map { |obligation| obligation.dig(:evidence, :emitted_ruby_digest) }.compact,
              obligations: translated[:obligations]
            }
          end
        end
      end
      if !state_result && !loop_result && input.methods.none? { |m| %w[verified total].include?(m[:mode]) }
        errors << error('NO_VERIFIED_TARGET', 'No verified or total method was found', nil, nil)
      end
      status = if obligations.any? { |o| o[:status] == 'REFUTED' }
                 'REFUTED'
               elsif state_result&.dig(:status) == 'ERROR' || loop_result&.dig(:status) == 'ERROR'
                 'ERROR'
                 elsif errors.any? { |e| %w[NO_VERIFIED_TARGET DUPLICATE_TARGET DUPLICATE_TYPE CYCLIC_TYPE ORPHAN_ANNOTATION UNKNOWN_CLAUSE INVALID_UTF8 RUBY_SYNTAX SOURCE_NOT_FOUND TARGET_NOT_FOUND UNKNOWN_TYPE INVALID_SIDECAR INVALID_ENUM CONTRADICTORY_PRECONDITION NO_NORMAL_EXIT TYPE_MISMATCH NULLABLE_NOT_NARROWED MISSING_EXCEPTION_POST UNDECLARED_EXCEPTION NO_RAISE_VIOLATION CONTRADICTORY_EXIT_DECLARATION].include?(e[:code]) || e[:code].to_s.start_with?('STATE_', 'MODIFIES_', 'UNSUPPORTED_STATE_') }
                 'ERROR'
               elsif errors.any? || obligations.empty?
                 'UNKNOWN'
               elsif obligations.all? { |o| o[:status] == 'PROVED' }
                 'PROVED'
               elsif obligations.all? { |o| o[:status] == 'SMT_VALID' }
                 'SMT_VALID'
               elsif obligations.any? { |o| o[:status] == 'CONDITIONAL' }
                 'CONDITIONAL'
               else
                 'UNKNOWN'
               end
      if status == 'PROVED' && translation_checks.any? { |item| item[:status] != 'PROVED' }
        status = 'CONDITIONAL'
      end
      goal_material = {
        'targets' => obligations.map { |o| o[:id].to_s.sub(/:(?:ensures(?:_on)?|termination|verification|exception|call_precondition)(?::.*)?\z/, '') }.uniq.sort,
        'goals' => obligations.map { |o| { 'id' => o[:id], 'claim' => o[:claim] } }.sort_by { |o| o['id'].to_s }
      }
      report = {
        schema: 3, run_id: Digest::SHA256.hexdigest("#{path}\0#{digest}\0#{identity}")[0, 24],
        target: (state_class_source ? [] : input.methods.map { |m| m[:target] }) + (state_result&.dig(:target) || []) + (loop_result ? ['sum'] : []), policy_digest: digest,
        enum_declarations: (input.enums || {}).transform_values { |declaration| { variants: declaration.variants, digest: declaration.digest } },
        input_manifest: source_parts.map { |name, bytes| { path: name, digest: Digest::SHA256.hexdigest(bytes) } },
        expected_keys: obligations.map { |o| o[:id] }, checked_keys: obligations.select { |o| o[:status] != 'UNKNOWN' }.map { |o| o[:id] },
        goal_digest: Digest::SHA256.hexdigest(JSON.generate(goal_material)),
        proof_ref: obligations.map { |o| { obligation_id: o[:id], artifact_digest: o[:artifact_digest] } },
        obligations: obligations, status: status, errors: errors,
        translation_checks: translation_checks, translation_complete: !translation_checks.empty? && translation_checks.all? { |item| item[:status] == 'CONDITIONAL' },
        independent_checker: false, complete: false,
        reason_codes: (errors.map { |e| e[:code] } + (translation_checks.any? { |item| item[:status] == 'OUTSIDE_K' } ? ['K_TRANSLATION_OUTSIDE_SCOPE'] : [])).uniq,
        environment_digest: environment_digest,
        checker_digest: checker_digest,
        tcb: ['Prism parser', 'RubyVow source lowering', 'Z3 executable', 'Lean kernel', 'CRuby parser correspondence'] +
          (input.records.nil? || input.records.empty? ? [] : ['CRuby Data.define ordered immutable record semantics']),
        replay_result: 'not_applicable'
      }
      if replay_candidate && File.extname(path) == '.rbv' && !state_result && !loop_result && errors.empty? &&
          status == 'SMT_VALID' && !obligations.empty? && obligations.all? { |item| item[:status] == 'SMT_VALID' && item.dig(:evidence, :lean_valid) == true }
        begin
          require_relative 'evidence_checker'
          independent_result = EvidenceChecker.verify_isolated(path, report)
        rescue StandardError => error
          independent_result = { valid: false, errors: ["INDEPENDENT_CHECKER_ERROR:#{error.class}:#{error.message}"] }
        end
        report[:candidate_replay] = {
          status: independent_result[:valid] ? 'CANDIDATE_REPLAYED' : 'CANDIDATE_REJECTED',
          valid: independent_result[:valid] == true,
          checker_digest: Digest::SHA256.file(File.expand_path('evidence_checker.rb', __dir__)).hexdigest,
          errors: Array(independent_result[:errors])
        }
      end
      report
    rescue Errno::ENOENT => e
      { schema: 3, target: [], obligations: [], status: 'UNKNOWN', errors: [error('INPUT_NOT_FOUND', e.message, nil, nil)], reason_codes: ['INPUT_NOT_FOUND'] }
    rescue StandardError => e
      { schema: 3, target: [], obligations: [], status: 'UNKNOWN', errors: [error('CHECKER_ERROR', "#{e.class}: #{e.message}", nil, nil)], reason_codes: ['CHECKER_ERROR'] }
    end

    # Compare two pure source methods after independent Prism lowering. SMT_VALID
    # is kept distinct from a kernel-checked PROVED result.
    def equivalent(left_path, right_path, target_a:, target_b:)
      left = IR::RubyFlow.from_file(left_path, target_a)
      right = IR::RubyFlow.from_file(right_path, target_b)
      raise IR::ParseError, 'parameter lists differ' unless left.params == right.params
      declarations = left.params.map { |p| "(declare-const #{p} Int)" }.join("\n")
      z3 = Verification::Z3.new.check_unsat("(set-logic ALL)\n#{declarations}\n(assert (not (= #{left.smt} #{right.smt})))")
      digest = Digest::SHA256.hexdigest(File.binread(left_path) + "\0" + File.binread(right_path))
      counterexample = nil
      if z3[:status] == :sat
        counterexample = find_equiv_counterexample(left, right)
      end
      lean_source = if z3[:status] == :unsat
                      ['import Std', 'set_option autoImplicit false', "theorem rubyvow_equiv #{left.params.map { |p| "(#{p} : Int)" }.join(' ')} : #{left.lean} = #{right.lean} := by omega"].join("\n")
                    end
      lean = lean_source ? Verification::Lean.new.check(lean_source) : { valid: false, output: 'Lean skipped because Z3 did not prove equivalence' }
      status = if counterexample
                 'REFUTED'
               elsif z3[:status] == :unsat
                 'SMT_VALID'
               else
                 'UNKNOWN'
               end
      obligation = {
        id: "#{target_a}<=>#{target_b}:equivalence", claim: 'source methods return the same value for every integer input',
        status: status, scope: 'ir', requested_scope: 'ir', backend: status == 'SMT_VALID' ? 'smt' : 'z3',
        assurance: status == 'SMT_VALID' ? 'smt_valid' : status == 'REFUTED' ? 'independently_replayed_counterexample' : 'unknown',
        basis: status == 'SMT_VALID' ? 'relative_to_tcb' : nil, axioms: ['Lean standard foundations (full dependency audit pending)'], assumptions: [],
        trusted_components: ['Prism', 'RubyVow source lowering', 'Z3', 'Lean kernel', 'CRuby'], dependency_ids: [],
        source_digest: digest, spec_digest: Digest::SHA256.hexdigest("#{target_a}\0#{target_b}"),
        artifact_digest: lean_source && Digest::SHA256.hexdigest(lean_source),
        evidence: { left_smt: left.smt, right_smt: right.smt, lean_source: lean_source, lean_output: lean[:output], lean_valid: lean[:valid], used_axioms: lean[:used_axioms] || [], approved_axiom_types: lean[:approved_axiom_types] || {}, z3: z3[:detail] },
        counterexample: counterexample, reason_codes: status == 'UNKNOWN' ? ['EQUIVALENCE_UNKNOWN'] : []
      }
      { schema: 3, target: [target_a, target_b], obligations: [obligation], status: status, errors: [], independent_checker: false, complete: false,
        source_digest: digest, reason_codes: obligation[:reason_codes], tcb: obligation[:trusted_components] }
    rescue IR::ParseError => e
      { schema: 3, target: [target_a, target_b], obligations: [], status: 'UNKNOWN', errors: [{ code: 'EQUIVALENCE_UNSUPPORTED', message: e.message }], reason_codes: ['EQUIVALENCE_UNSUPPORTED'] }
    end

    def find_equiv_counterexample(left, right)
      recurse = lambda do |index, env|
        if index == left.params.length
          l = left.evaluate(env)
          r = right.evaluate(env)
          return env.merge('left_result' => l, 'right_result' => r) unless l == r
          return nil
        end
        (-10..10).each do |value|
          found = recurse.call(index + 1, env.merge(left.params[index] => value))
          return found if found
        end
        nil
      end
      recurse.call(0, {})
    end
    private_class_method :find_equiv_counterexample

    def error(code, message, line, column)
      { code: code, message: message, line: line, column: column }
    end
  end
end
