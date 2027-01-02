# frozen_string_literal: true

require "json"
require "digest"
require_relative "evidence_checker"
require_relative "frontend/source"
require_relative "ir/expression"
require_relative "verification/z3"

module RubyVow
  module SpecDiff
    module_function

    def compare(old_path, new_path, approval_path:)
      old = contract_inventory(old_path)
      fresh = contract_inventory(new_path)
      return { schema: 3, status: "UNSUPPORTED", complete: false, reason_codes: ["NO_COMPARABLE_CONTRACTS"] } if old[:contracts].empty? || fresh[:contracts].empty?
      old_by_id = unique_contract_map(old[:contracts])
      new_by_id = unique_contract_map(fresh[:contracts])
      ids = (old_by_id.keys | new_by_id.keys).sort
      changes = ids.filter_map do |id|
        old_row = old_by_id[id]
        new_row = new_by_id[id]
        next if old_row&.fetch("claim") == new_row&.fetch("claim")
        classify_change(id, old_row, new_row)
      end
      return base_result("UNCHANGED", old, fresh, changes, nil) if changes.empty?

      payload = { "old_digest" => old[:digest], "new_digest" => fresh[:digest], "changes" => changes }
      change_digest = Digest::SHA256.hexdigest(JSON.generate(payload))
      before_lock = File.file?(approval_path) ? Digest::SHA256.file(approval_path).hexdigest : nil
      lock = File.file?(approval_path) ? JSON.parse(File.read(approval_path)) : { "schema" => 1, "approvals" => [] }
      unless lock.is_a?(Hash) && lock["schema"] == 1 && lock["approvals"].is_a?(Array)
        return { schema: 3, status: "ERROR", complete: false, errors: [{ code: "APPROVAL_LOCK_INVALID" }] }
      end
      after_lock = File.file?(approval_path) ? Digest::SHA256.file(approval_path).hexdigest : nil
      return { schema: 3, status: "ERROR", complete: false, errors: [{ code: "APPROVAL_LOCK_CHANGED_DURING_CHECK" }] } unless before_lock == after_lock

      claimed_approval = lock["approvals"].any? do |entry|
        entry.is_a?(Hash) && entry["change_digest"] == change_digest &&
          entry["old_digest"] == old[:digest] && entry["new_digest"] == fresh[:digest] &&
          entry["reviewed_by"].is_a?(String) && !entry["reviewed_by"].strip.empty? &&
          !%w[rubyvow ai agent].include?(entry["reviewed_by"].strip.downcase)
      end
      result = base_result("UNAPPROVED_CHANGE", old, fresh, changes, change_digest)
      result[:approval_lock_digest] = after_lock
      result[:reason_codes] = ["APPROVAL_REQUIRED"]
      result[:reason_codes] << "SPEC_CHANGE_REVIEW_REQUIRED" if changes.any? { |change| change["review_required"] }
      result[:reason_codes] << "APPROVAL_SOURCE_UNTRUSTED" if claimed_approval
      result
    rescue JSON::ParserError => e
      { schema: 3, status: "ERROR", complete: false, errors: [{ code: "APPROVAL_LOCK_JSON", message: e.message }] }
    rescue StandardError => e
      { schema: 3, status: "ERROR", complete: false, errors: [{ code: "SPEC_DIFF_ERROR", message: "#{e.class}: #{e.message}" }] }
    end

    def base_result(status, old, fresh, changes, change_digest)
      { schema: 3, status: status, complete: status == "UNCHANGED" || status == "APPROVED_CHANGE",
        old_digest: old[:digest], new_digest: fresh[:digest], changes: changes,
        change_digest: change_digest, reason_codes: status == "UNAPPROVED_CHANGE" ? ["APPROVAL_REQUIRED"] : [] }
    end

    def unique_contract_map(rows)
      grouped = rows.group_by { |row| row.fetch("id") }
      duplicate_ids = grouped.select { |_id, entries| entries.length != 1 }.keys
      raise ArgumentError, "duplicate contract inventory ids: #{duplicate_ids.join(', ')}" unless duplicate_ids.empty?
      grouped.transform_values(&:first)
    end

    def classify_change(id, old_row, new_row)
      old_claim = old_row&.fetch("claim")
      new_claim = new_row&.fetch("claim")
      kind = (new_row || old_row).fetch("kind")
      classification, review = case kind
                               when "requires"
                                 classify_implication(old_claim, new_claim, (new_row || old_row).fetch("context"), :precondition)
                               when "ensures", "ensures_on"
                                 classify_implication(old_claim, new_claim, (new_row || old_row).fetch("context"), :guarantee)
                               when "needs"
                                 classify_set_change(old_claim, new_claim, "assumption_increase", "assumption_reduction")
                               when "reads", "writes", "fails", "yields", "nondeterministic", "pure"
                                 classify_effect_change(kind, old_claim, new_claim)
                               when "mode"
                                 ["verification_mode_changed_requires_review", true]
                               when "input_domain"
                                 ["input_domain_changed_requires_review", true]
                               else
                                 [old_row.nil? ? "contract_added_requires_review" : new_row.nil? ? "contract_removed_requires_review" : "contract_change_requires_review", true]
                               end
      { "id" => id, "kind" => kind, "old_claim" => old_claim, "new_claim" => new_claim,
        "classification" => classification, "review_required" => review }
    end

    def classify_implication(old_claim, new_claim, context, contract_kind)
      old_claim ||= "true"
      new_claim ||= "true"
      old_implies_new = implication(old_claim, new_claim, context)
      new_implies_old = implication(new_claim, old_claim, context)
      return ["implication_unknown_requires_review", true] if [old_implies_new, new_implies_old].include?(:unknown)
      return ["semantically_equivalent", false] if old_implies_new && new_implies_old
      if contract_kind == :precondition
        return ["input_domain_narrowed", false] if new_implies_old
        return ["input_domain_widened", false] if old_implies_new
        ["input_domain_changed_requires_review", true]
      else
        return ["guarantee_strengthened", false] if new_implies_old
        return ["guarantee_weakened", false] if old_implies_new
        ["guarantee_changed_requires_review", true]
      end
    end

    # Returns true only when the supported integer fragment proves `left => right`.
    # A solver timeout, unsupported expression, or non-Integer signature is unknown.
    def implication(left, right, context)
      parameter_types = context.fetch("parameters").to_h
      return :unknown unless parameter_types.values.all? { |type| type == "Integer" }
      environment = parameter_types.to_h { |name, _type| [name, :integer] }
      environment["result"] = :integer
      left_expression = IR::Expression.new(left)
      right_expression = IR::Expression.new(right)
      return :unknown unless left_expression.inferred_type(left_expression.tree, environment) == :boolean &&
                             right_expression.inferred_type(right_expression.tree, environment) == :boolean
      names = (variable_names(left_expression.tree) + variable_names(right_expression.tree)).uniq - %w[true false]
      return :unknown unless names.all? { |name| environment.key?(name) }
      declarations = parameter_types.keys.sort.map { |name| "(declare-const #{name} Int)" }
      declarations << "(declare-const result Int)" if [left, right].any? { |claim| claim.match?(/\bresult\b/) }
      script = "(set-logic ALL)\n#{declarations.join("\n")}\n(assert #{left_expression.smt})\n(assert (not #{right_expression.smt}))"
      result = Verification::Z3.new(timeout_ms: 3000).check_unsat(script)
      return true if result[:status] == :unsat
      return :unknown unless result[:status] == :sat
      replay_implication_counterexample(left_expression, right_expression, names, names, script) ? false : :unknown
    rescue IR::ParseError, KeyError, TypeError
      :unknown
    end

    # Z3's SAT status alone is not a counterexample. Request the solver model,
    # decode it, and check both sides with the independent IR evaluator.
    def replay_implication_counterexample(left, right, names, parameters, script)
      environment = implication_model(script, parameters)
      return false unless environment && (names - environment.keys).empty?
      left.evaluate(environment) == true && right.evaluate(environment) == false
    rescue IR::ParseError, KeyError, TypeError, ZeroDivisionError
      false
    end

    def implication_model(script, parameters)
      return nil if parameters.any? { |name| !name.match?(/\A[a-zA-Z_][a-zA-Z0-9_]*\z/) }
      executable = ENV.fetch("RUBYVOW_Z3", "z3")
      get_values = parameters.empty? ? "" : "(get-value (#{parameters.join(' ')}))\n"
      result = Verification::ProcessRunner.run([executable, "-in", "-smt2"],
        input: "#{script}\n(check-sat)\n#{get_values}", timeout_seconds: 4)
      return nil if result[:timeout] || !result[:status]&.success?
      output = result[:out].strip
      return nil unless output.match?(/\Asat(?:\s|\z)/)
      return {} if parameters.empty?
      values = {}
      parameters.each do |name|
        match = output.match(/\(\s*#{Regexp.escape(name)}\s+(-?\d+|\(-\s+\d+\)|true|false)\s*\)/m)
        return nil unless match
        value = match[1]
        values[name] = if value == "true"
                         true
                       elsif value == "false"
                         false
                       elsif value.start_with?("(-")
                         -Integer(value[/\d+/], 10)
                       else
                         Integer(value, 10)
                       end
      end
      values
    end

    def variable_names(tree)
      return [] unless tree.is_a?(Array)
      names = tree[0] == :var ? [tree[1].to_s] : []
      names + tree.drop(1).flat_map { |child| child.is_a?(Array) ? variable_names(child) : [] }
    end

    def classify_set_change(old_claim, new_claim, expanded, reduced)
      old_set = effect_set(old_claim)
      new_set = effect_set(new_claim)
      return ["effect_row_changed_requires_review", true] unless old_set && new_set
      return ["semantically_equivalent", false] if old_set == new_set
      return [expanded, false] if (old_set - new_set).empty?
      return [reduced, false] if (new_set - old_set).empty?
      ["effect_row_changed_requires_review", true]
    end

    def classify_effect_change(kind, old_claim, new_claim)
      if kind == "pure"
        return ["pure_declaration_added", false] if old_claim == "false" && new_claim == "true"
        return ["pure_declaration_removed", false] if old_claim == "true" && new_claim == "false"
        return ["effect_row_changed_requires_review", true]
      end
      if kind == "yields"
        order = { "none" => 0, "once" => 1, "at_most_once" => 2, "many" => 3 }
        old_rank = order[old_claim]
        new_rank = order[new_claim]
        return ["effect_expansion", false] if old_rank && new_rank && new_rank > old_rank
        return ["effect_reduction", false] if old_rank && new_rank && new_rank < old_rank
        return ["effect_row_changed_requires_review", true]
      end
      if kind == "nondeterministic"
        return ["effect_expansion", false] if old_claim == "false" && new_claim == "true"
        return ["effect_reduction", false] if old_claim == "true" && new_claim == "false"
        return ["effect_row_changed_requires_review", true]
      end
      classify_set_change(old_claim, new_claim, "effect_expansion", "effect_reduction")
    end

    def effect_set(claim)
      return nil if claim.nil?
      return [] if claim == "none" || claim == "false"
      claim.split(",").map(&:strip).reject(&:empty?).uniq.sort
    end

    # Compare the full declared interface, not just requires/ensures claims.
    # The inventory comes from the frontend contract parser so effects and
    # signatures participate without treating implementation body edits as
    # specification edits.
    def contract_inventory(path)
      parsed = Frontend::Source.new(path, File.read(path, encoding: "UTF-8")).parse
      unless parsed.errors.empty?
        raise ArgumentError, "contract inventory is invalid: #{parsed.errors.map { |error| error[:code] }.uniq.join(', ')}"
      end
      independent = EvidenceChecker.expected_from_source(path)
      independent_targets = Array(independent[:contracts]).map { |row| row["target"] }.compact.uniq.sort
      parsed_targets = parsed.methods.map { |method| method[:target].to_s }.uniq.sort
      unless independent_targets == parsed_targets
        raise ArgumentError, "independent contract inventory differs from frontend inventory"
      end
      contracts = parsed.methods.flat_map do |method|
        target = method.fetch(:target)
        signature = {
          "parameters" => Array(method[:params]).map { |parameter| [parameter[:name].to_s, parameter[:type].to_s] },
          "return_type" => method[:return_type].to_s
        }
        context = { "parameters" => Array(method[:params]).map { |parameter| [parameter[:name].to_s, parameter[:type].to_s] } }
        rows = [
          inventory_row(target, "mode", method[:mode].to_s, context),
          inventory_row(target, "input_domain", JSON.generate(signature), context),
          inventory_row(target, "pure", Array(method[:clauses]).any? { |clause| clause[:kind].to_s == "pure" } ? "true" : "false", context)
        ]
        clauses = Array(method[:clauses])
        %w[requires ensures].each do |kind|
          claims = clauses.select { |clause| clause[:kind].to_s == kind }.map { |clause| clause[:text].to_s.strip }.sort
          rows << inventory_row(target, kind, claims.empty? && kind == "requires" ? "true" : claims.join(" && "), context) if kind == "requires" || !claims.empty?
        end
        clauses.select { |clause| clause[:kind].to_s == "ensures_on" }.group_by { |clause| clause[:exception].to_s }.each do |exception, entries|
          claim = entries.map { |clause| clause[:text].to_s.strip }.sort.join(" && ")
          rows << inventory_row(target, "ensures_on", claim, context, exception: exception)
        end
        %w[needs reads writes fails].each do |kind|
          entries = clauses.select { |clause| clause[:kind].to_s == kind }
          set = entries.flat_map { |clause| effect_set(clause[:text].to_s.strip) || [] }.uniq.sort
          rows << inventory_row(target, kind, set.empty? ? "none" : set.join(","), context)
        end
        yields = clauses.find { |clause| clause[:kind].to_s == "yields" }
        rows << inventory_row(target, "yields", yields ? yields[:text].to_s : "none", context)
        nondeterministic = clauses.any? { |clause| clause[:kind].to_s == "nondeterministic" }
        rows << inventory_row(target, "nondeterministic", nondeterministic ? "true" : "false", context)
        rows
      end
      unique_contract_map(contracts)
      { digest: Digest::SHA256.file(path).hexdigest, contracts: contracts }
    end

    def inventory_row(target, kind, claim, context, exception: nil)
      id = [target, kind, exception, (kind == "ensures_on" ? "1" : nil)].compact.join(":")
      { "id" => id, "kind" => kind, "claim" => claim, "context" => context }
    end
  end
end
