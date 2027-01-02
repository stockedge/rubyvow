# frozen_string_literal: true

require "digest"
require "json"

module RubyVow
  module Analysis
    # Structural checker for a normalized service/resource manifest emitted by
    # a frontend. It never evaluates Ruby. Results are scoped to that manifest
    # and cannot establish that source code was lowered completely.
    module Services
      EFFECT_KEYS = %w[needs reads writes fails].freeze
      CONSUMING_EVENTS = %w[release consume return_owned].freeze
      RESOURCE_OUTCOMES = %w[normal return break next exception cancel].freeze
      module_function

      def analyze(manifest)
        normalized = stringify(manifest)
        unless normalized.is_a?(Hash)
          return result([], [issue("MANIFEST_SHAPE", "manifest must be an object", "UNKNOWN")], "UNKNOWN")
        end
        obligations = []
        errors = []
        services = index_named(normalized.fetch("services", []), "service", errors)
        providers = index_named(normalized.fetch("providers", []), "provider", errors)
        providers.each_value do |provider|
          next unless provider.key?("service")
          unless valid_name?(provider["service"]) && services.key?(provider["service"])
            errors << issue("SERVICE_PROVIDER_MAPPING", "provider #{provider.fetch('name')} must map to a declared fully qualified service", "REFUTED")
          end
        end

        if services.empty? && providers.empty? && Array(normalized["resource_paths"]).empty? && Array(normalized["task_scopes"]).empty?
          errors << issue("NO_ANALYSIS_TARGET", "service/resource manifest has no targets", "UNKNOWN")
        end

        services.each_value do |service|
          check_service(service, providers, obligations, errors)
        end
        provider_order = check_provider_graph(providers, obligations, errors)
        Array(normalized["scopes"]).each_with_index do |scope, index|
          check_scope(scope, services, providers, obligations, errors, index)
        end
        resource_cleanup_order = Array(normalized["resource_paths"]).each_with_index.map do |path, index|
          check_resource_path(path, obligations, errors, index)
        end
        Array(normalized["task_scopes"]).each_with_index do |scope, index|
          check_task_scope(scope, obligations, errors, index)
        end

        state = if obligations.any? { |o| o["status"] == "REFUTED" } || errors.any? { |e| e["status"] == "REFUTED" }
                  "REFUTED"
                elsif errors.any? || obligations.empty? || obligations.any? { |o| o["status"] == "UNKNOWN" }
                  "UNKNOWN"
                else
                  "TESTED"
                end
        output = result(obligations, errors, state)
        output["provider_order"] = provider_order
        output["resource_cleanup_order"] = resource_cleanup_order
        output
      rescue StandardError => error
        result([], [issue("ANALYSIS_ERROR", "#{error.class}: #{error.message}", "UNKNOWN")], "UNKNOWN")
      end

      def result(obligations, errors, status)
        { "schema" => 3, "kind" => "rubyvow_service_resource_analysis",
          "status" => status, "complete" => false, "scope" => "normalized declaration manifest",
          "independent_checker" => true, "obligations" => obligations, "errors" => errors,
          "source_semantics" => "not established by this checker" }
      end
      private_class_method :result

      def stringify(value)
        case value
        when Hash then value.to_h { |key, item| [key.to_s, stringify(item)] }
        when Array then value.map { |item| stringify(item) }
        else value
        end
      end
      private_class_method :stringify

      def index_named(items, kind, errors)
        unless items.is_a?(Array)
          errors << issue("#{kind.upcase}_LIST", "#{kind}s must be an array", "UNKNOWN")
          return {}
        end
        items.each_with_object({}) do |item, index|
          unless item.is_a?(Hash) && valid_name?(item["name"])
            errors << issue("#{kind.upcase}_NAME", "#{kind} requires a fully qualified constant-style name", "REFUTED")
            next
          end
          if index.key?(item["name"])
            errors << issue("#{kind.upcase}_DUPLICATE", "duplicate #{kind} #{item['name']}", "REFUTED")
          else
            index[item["name"]] = item
          end
        end
      end
      private_class_method :index_named

      def check_service(service, providers, obligations, errors)
        name = service.fetch("name")
        operations = service["operations"]
        unless operations.is_a?(Hash) && !operations.empty?
          errors << issue("SERVICE_OPERATIONS", "#{name} needs an operation map", "UNKNOWN")
          return
        end
        mapped = providers.values.select { |candidate| provider_service_name(candidate) == name }
        if mapped.empty?
          obligations << obligation("service:#{name}:provider", "service #{name} has a provider", "UNKNOWN")
          return
        end
        chain = provider_chain_for_service(providers, name)
        unless chain
          errors << issue("SERVICE_PROVIDER_MAPPING", "#{name} must resolve to one complete, unambiguous provider chain", "REFUTED")
          return
        end
        contract_ops = operations.keys.sort
        chain.each do |provider|
          provider_ops = provider.fetch("operations", {}).keys.sort
          if contract_ops != provider_ops
            errors << issue("SERVICE_OPERATION_SET", "provider #{provider.fetch('name')} does not match the service operation set for #{name}", "REFUTED")
            next
          end
          contract_ops.each do |operation|
            contract = operations.fetch(operation)
            implementation = provider.fetch("operations").fetch(operation)
            compare_operation(name, operation, contract, implementation, obligations, errors,
                              provider_name: provider.fetch("name"))
          end
        end
      end
      private_class_method :check_service

      def provider_service_name(provider)
        provider.fetch("service", provider.fetch("name"))
      end
      private_class_method :provider_service_name

      def provider_for_service(providers, service_name)
        provider_chain_for_service(providers, service_name)&.first
      end
      private_class_method :provider_for_service

      def provider_chain_for_service(providers, service_name)
        candidates = providers.values.select { |provider| provider_service_name(provider) == service_name }
        roots = candidates.reject do |candidate|
          candidates.any? { |wrapper| wrapper["wrapper_for"] == candidate.fetch("name") }
        end
        return nil unless roots.one?
        chain = []
        current = roots.first
        while current
          return nil if chain.any? { |item| item.fetch("name") == current.fetch("name") }
          chain << current
          wrapped_name = current["wrapper_for"]
          break unless wrapped_name
          current = providers[wrapped_name]
          return nil unless current && candidates.include?(current)
        end
        chain.length == candidates.length ? chain : nil
      end
      private_class_method :provider_chain_for_service

      def compare_operation(service, operation, contract, implementation, obligations, errors, provider_name: service)
        provider_part = provider_name == service ? "" : ":provider:#{provider_name}"
        id = "service:#{service}#{provider_part}:#{operation}"
        %w[requires ensures].each do |key|
          declared = canonical_formula(contract[key])
          actual = canonical_formula(implementation[key])
          relation = formula_refinement(key, declared, actual)
          if relation.nil?
            obligations << obligation("#{id}:#{key}", "#{key} refinement", "UNKNOWN")
          elsif relation
            obligations << obligation("#{id}:#{key}", "#{key} refinement", "TESTED",
                                      "bounded implication over conjunctions of identical atoms")
          else
            errors << issue("CONTRACT_REFINEMENT", "#{service}.#{operation} changes the #{key} implication", "REFUTED")
            obligations << obligation("#{id}:#{key}", "#{key} refinement", "REFUTED",
                                      "bounded implication counterexample over conjunction atoms")
          end
        end
        expected = normalize_effects(contract["effects"])
        actual = normalize_effects(implementation["effects"])
        if expected.nil? || actual.nil?
          obligations << obligation("#{id}:effects", "implementation effects fit service upper bound", "UNKNOWN")
          return
        end
        if actual["unknown"]
          errors << issue("EFFECT_UNKNOWN", "#{service}.#{operation} has unresolved effects", "UNKNOWN")
          obligations << obligation("#{id}:effects", "implementation effects fit service upper bound", "UNKNOWN")
          return
        end
        violations = EFFECT_KEYS.flat_map do |key|
          extra = actual.fetch(key) - expected.fetch(key)
          extra.map { |item| "#{key}:#{item}" }
        end
        %w[nondeterministic unknown].each do |key|
          violations << key if actual.fetch(key) && !expected.fetch(key)
        end
        if violations.empty?
          obligations << obligation("#{id}:effects", "implementation effects fit service upper bound", "TESTED")
        else
          errors << issue("EFFECT_EXCESS", "#{service}.#{operation} exceeds declared effects: #{violations.join(', ')}", "REFUTED")
          obligations << obligation("#{id}:effects", "implementation effects fit service upper bound", "REFUTED")
        end
      end
      private_class_method :compare_operation

      # For conjunctions of opaque atoms, precondition refinement is
      # contract.requires => implementation.requires, while postcondition
      # refinement is implementation.ensures => contract.ensures. This decides
      # equality and subset cases without claiming a general expression proof.
      def formula_refinement(kind, declared, actual)
        return nil unless declared && actual
        declared_parts = conjunction_atoms(declared)
        actual_parts = conjunction_atoms(actual)
        return nil unless declared_parts && actual_parts
        if kind == "requires"
          (actual_parts - declared_parts).empty?
        else
          (declared_parts - actual_parts).empty?
        end
      end
      private_class_method :formula_refinement

      def conjunction_atoms(formula)
        parts = formula.split(/\s*&&\s*/).map do |part|
          atom = part.strip
          while atom.start_with?("(") && atom.end_with?(")")
            atom = atom[1...-1].strip
          end
          return nil if atom.empty? || atom.match?(/[()]/)
          atom
        end
        parts.uniq
      end
      private_class_method :conjunction_atoms

      def check_provider_graph(providers, obligations, errors)
        providers.each_value do |provider|
          name = provider.fetch("name")
          needs = string_list(provider["needs"])
          if needs.nil?
            errors << issue("PROVIDER_NEEDS", "#{name} needs must be an array of service names", "UNKNOWN")
            next
          end
          unknown = needs.reject { |need| providers.key?(need) }
          unless unknown.empty?
            errors << issue("PROVIDER_DEPENDENCY", "#{name} has unresolved needs: #{unknown.join(', ')}", "UNKNOWN")
          end
          if provider["wrapper"] && !provider["wrapper_for"]
            errors << issue("RESOURCE_WRAPPER", "#{name} wrapper must name its wrapped provider", "REFUTED")
          end
          if provider["wrapper_for"]
            target = providers[provider["wrapper_for"]]
            unless target
              errors << issue("RESOURCE_WRAPPER", "#{name} names missing wrapped provider #{provider['wrapper_for']}", "REFUTED")
            else
              unless needs.include?(target.fetch("name"))
                errors << issue("RESOURCE_WRAPPER", "#{name} must declare its wrapped provider in needs", "REFUTED")
              end
              if provider_service_name(target) != provider_service_name(provider)
                errors << issue("RESOURCE_WRAPPER", "#{name} maps to a different service than wrapped provider #{target.fetch('name')}", "REFUTED")
              end
            end
          end
          acquire = provider["acquire"]
          release = provider["release"]
          if !!acquire != !!release
            errors << issue("RESOURCE_PAIR", "#{name} must declare acquire and release together", "REFUTED")
          elsif acquire
            if provider["wrapper"] && (!provider["wrapper_for"] || !needs.include?(provider["wrapper_for"]))
              errors << issue("RESOURCE_WRAPPER", "#{name} wrapper must acquire its declared wrapped service", "REFUTED")
            end
            if normalize_effects(provider["acquire_effects"]).nil? || normalize_effects(provider["release_effects"]).nil?
              errors << issue("RESOURCE_EFFECT_UNKNOWN", "#{name} must declare acquire and release effects", "UNKNOWN")
            end
          end
          obligations << obligation("provider:#{name}:needs", "provider dependencies are declared", unknown.empty? ? "TESTED" : "UNKNOWN")
        end

        state = {}
        visit = lambda do |name, stack|
          return if state[name] == :done
          if state[name] == :visiting
            errors << issue("PROVIDER_CYCLE", "provider dependency cycle: #{(stack + [name]).join(' -> ')}", "REFUTED")
            return
          end
          state[name] = :visiting
          provider = providers[name]
          Array(provider && provider["needs"]).each { |dependency| visit.call(dependency, stack + [name]) if providers.key?(dependency) }
          state[name] = :done
        end
        providers.each_key { |name| visit.call(name, []) }
        cycle = errors.any? { |e| e["code"] == "PROVIDER_CYCLE" }
        obligations << obligation("providers:acyclic", "provider dependency graph is acyclic", cycle ? "REFUTED" : "TESTED")
        return [] if cycle
        pending = providers.values.dup
        ordered = []
        until pending.empty?
          ready = pending.select { |provider| (Array(provider["needs"]) - ordered.map { |item| item.fetch("name") }).empty? }
          return [] if ready.empty?
          ordered.concat(ready)
          pending -= ready
        end
        ordered.map { |provider| provider.fetch("name") }
      end
      private_class_method :check_provider_graph

      def check_scope(scope, services, providers, obligations, errors, index)
        unless scope.is_a?(Hash) && scope["bindings"].is_a?(Array)
          errors << issue("PROVIDE_SCOPE", "scope #{index} needs a bindings array", "UNKNOWN")
          return
        end
        seen = {}
        bindings = scope.fetch("bindings")
        bindings.each do |binding|
          unless binding.is_a?(Hash) && services.key?(binding["service"])
            errors << issue("PROVIDE_UNKNOWN_SERVICE", "scope #{index} binds an undeclared service", "REFUTED")
            next
          end
          name = binding.fetch("service")
          if seen[name]
            errors << issue("PROVIDE_DUPLICATE", "scope #{index} provides #{name} more than once", "REFUTED")
          end
          seen[name] = true
          provider = provider_for_service(providers, name)
          obligations << obligation("scope:#{index}:#{name}", "scope provides a declared service", provider ? "TESTED" : "UNKNOWN")
        end
        allowed = string_list(scope["allowed_roots"])
        declared = normalize_effects(scope["declared_effects"])
        effective = empty_effects
        bound_names = bindings.filter_map { |binding| binding["service"] if binding.is_a?(Hash) }
        bindings.each do |binding|
          next unless binding.is_a?(Hash) && (provider = provider_for_service(providers, binding["service"]))
          reachable = provider_closure(provider, providers)
          reachable.each do |dependency|
            declared_effects = authority_effects(dependency)
            next unless declared_effects
            next unless %w[reads writes fails].any? { |key| !declared_effects.fetch(key).empty? }
            if allowed.nil? || !dependency["root"].is_a?(String)
              errors << issue("PROVIDE_ROOT_UNKNOWN", "scope #{index} or provider #{dependency['name']} lacks a declared authority root", "UNKNOWN")
            elsif !allowed.include?(dependency["root"])
              errors << issue("PROVIDE_ROOT", "#{dependency['name']} is not allowed to introduce effects at this root", "REFUTED")
            end
          end
          provider_effects = effective_provider_effects(provider, providers, [])
          if provider_effects.nil?
            errors << issue("PROVIDER_EFFECT_UNKNOWN", "effective effects for #{provider['name']} are incomplete", "UNKNOWN")
            next
          end
          merge_effects!(effective, provider_effects)
        end
        # Needs supplied by this same scope are hidden. Dependencies introduced
        # by the selected providers remain visible to the caller.
        effective["needs"] -= bound_names
        if declared.nil?
          errors << issue("SCOPE_EFFECT_UNKNOWN", "scope #{index} needs declared_effects", "UNKNOWN")
        elsif effective["unknown"]
          errors << issue("EFFECT_UNKNOWN", "scope #{index} contains unresolved provider effects", "UNKNOWN")
          obligations << obligation("scope:#{index}:effects", "provider effects are declared at the supply point", "UNKNOWN")
        else
          extra = effect_difference(effective, declared)
          if extra.empty?
            obligations << obligation("scope:#{index}:effects", "provider effects are declared at the supply point", "TESTED")
          else
            errors << issue("EFFECT_EXCESS", "scope #{index} omits transitive effects: #{extra.join(', ')}", "REFUTED")
            obligations << obligation("scope:#{index}:effects", "provider effects are declared at the supply point", "REFUTED")
          end
        end
      end
      private_class_method :check_scope

      def check_resource_path(path, obligations, errors, index)
        unless path.is_a?(Hash) && path["events"].is_a?(Array)
          errors << issue("RESOURCE_PATH", "resource path #{index} needs an events array", "UNKNOWN")
          return
        end
        outcome = path.fetch("outcome", "normal")
        unless RESOURCE_OUTCOMES.include?(outcome)
          errors << issue("RESOURCE_OUTCOME_UNKNOWN", "resource path #{index} has an unsupported exit outcome", "UNKNOWN")
          obligations << obligation("resource:path:#{index}", "resource cleanup covers a declared exit", "UNKNOWN")
          return []
        end
        live = {}
        error_start = errors.length
        deferred = {}
        defer_order = []
        cleanup_order = []
        exited = false
        path.fetch("events").each_with_index do |event, event_index|
          unless event.is_a?(Hash) && (event["op"] == "scope_exit" || event["name"].is_a?(String))
            errors << issue("RESOURCE_EVENT", "resource event #{index}.#{event_index} is malformed", "UNKNOWN")
            next
          end
          name = event["name"]
          if exited
            errors << issue("RESOURCE_AFTER_EXIT", "resource event occurs after path #{index} exit", "REFUTED")
            next
          end
          case event["op"]
          when "acquire"
            if live[name]
              errors << issue("RESOURCE_DOUBLE_ACQUIRE", "#{name} acquired twice on path #{index}", "REFUTED")
            else
              live[name] = true
              deferred[name] = false
            end
          when "use"
            if deferred[name]
              errors << issue("RESOURCE_USE_AFTER_DEFER", "#{name} may only be borrowed after defer on path #{index}", "REFUTED")
            elsif !live[name]
              errors << issue("RESOURCE_USE_AFTER_CONSUME", "#{name} used without ownership on path #{index}", "REFUTED")
            end
          when "borrow"
            errors << issue("RESOURCE_USE_AFTER_CONSUME", "#{name} borrowed without ownership on path #{index}", "REFUTED") unless live[name]
          when "capture", "escape"
            if live[name]
              errors << issue("RESOURCE_ESCAPE", "linear resource #{name} escapes its owning scope on path #{index}", "REFUTED")
            else
              errors << issue("RESOURCE_USE_AFTER_CONSUME", "#{name} escapes without ownership on path #{index}", "REFUTED")
            end
          when "defer", "errdefer"
            if !live[name] || deferred[name]
              errors << issue("RESOURCE_DEFER", "#{name} cannot be deferred on path #{index}", "REFUTED")
            else
              deferred[name] = true
              defer_order << [name, event["op"]]
            end
          when "move"
            target = event["target"]
            if !live[name] || !target.is_a?(String) || live[target]
              errors << issue("RESOURCE_MOVE", "invalid ownership move for #{name} on path #{index}", "REFUTED")
            else
              deferred_state = deferred[name]
              live.delete(name)
              deferred.delete(name)
              live[target] = true
              deferred[target] = deferred_state
              defer_order.map! { |deferred_name, kind| [deferred_name == name ? target : deferred_name, kind] }
            end
          when "scope_exit"
            defer_order.reverse_each do |deferred_name, kind|
              next unless deferred[deferred_name]
              next if kind == "errdefer" && !%w[exception cancel].include?(outcome)
              live.delete(deferred_name)
              deferred.delete(deferred_name)
              cleanup_order << { "resource" => deferred_name, "kind" => kind, "outcome" => outcome }
            end
            exited = true
          when *CONSUMING_EVENTS
            if !live[name]
              errors << issue("RESOURCE_DOUBLE_CONSUME", "#{name} consumed without ownership on path #{index}", "REFUTED")
            else
              live.delete(name)
              deferred.delete(name)
            end
          else
            errors << issue("RESOURCE_EVENT_UNKNOWN", "unsupported resource event #{event['op'].inspect}", "UNKNOWN")
          end
        end
        errors << issue("RESOURCE_MISSING_EXIT", "resource path #{index} has no scope_exit event", "UNKNOWN") unless exited
        unconsumed = live.keys
        if unconsumed.any?
          errors << issue("RESOURCE_LEAK", "resources not consumed on path #{index}: #{unconsumed.join(', ')}", "REFUTED")
        end
        path_errors = errors.drop(error_start)
        state = if path_errors.any? { |e| e["status"] == "REFUTED" }
                  "REFUTED"
                elsif path_errors.any? { |e| e["status"] == "UNKNOWN" }
                  "UNKNOWN"
                else
                  "TESTED"
                end
        obligations << obligation("resource:path:#{index}", "each acquired resource is consumed exactly once on path #{index}", state)
        cleanup_order
      end
      private_class_method :check_resource_path

      def check_task_scope(scope, obligations, errors, index)
        unless scope.is_a?(Hash) && scope["events"].is_a?(Array) && scope["limit"].is_a?(Integer) && scope["limit"].positive?
          errors << issue("TASK_SCOPE", "task scope #{index} needs positive constant limit and events", "UNKNOWN")
          return
        end
        tasks = {}
        error_start = errors.length
        active = 0
        exited = false
        scope.fetch("events").each do |event|
          unless event.is_a?(Hash) && (event["op"] == "scope_exit" || event["task"].is_a?(String))
            errors << issue("TASK_EVENT", "task scope #{index} has malformed event", "UNKNOWN")
            next
          end
          id = event["task"]
          if exited
            errors << issue("TASK_AFTER_EXIT", "task event occurs after scope #{index} exit", "REFUTED")
            next
          end
          case event["op"]
          when "fork"
            if tasks.key?(id)
              errors << issue("TASK_DUPLICATE", "task #{id} forked twice", "REFUTED")
            else
              active += 1
              tasks[id] = { awaited: false, joined: false, escaped: !!event["escapes"] }
              errors << issue("TASK_LIMIT", "task limit exceeded", "REFUTED") if active > scope.fetch("limit")
            end
          when "await"
            task = tasks[id]
            if !task || task[:awaited]
              errors << issue("TASK_AWAIT", "task #{id} awaited without a live handle or more than once", "REFUTED")
            else
              task[:awaited] = true
              task[:joined] = true
              active -= 1
            end
          when "join"
            task = tasks[id]
            if !task || task[:joined]
              errors << issue("TASK_JOIN", "task #{id} joined without a live task or more than once", "REFUTED")
            else
              task[:joined] = true
              active -= 1
            end
          when "scope_exit"
            exited = true
            tasks.each do |task_id, task|
              errors << issue("TASK_ESCAPE", "task #{task_id} handle escapes scope", "REFUTED") if task[:escaped]
              errors << issue("TASK_UNJOINED", "task #{task_id} is not joined at scope exit", "REFUTED") unless task[:joined]
            end
          else
            errors << issue("TASK_EVENT_UNKNOWN", "unsupported task event #{event['op'].inspect}", "UNKNOWN")
          end
        end
        errors << issue("TASK_MISSING_EXIT", "task scope #{index} has no scope_exit", "UNKNOWN") unless exited
        scope_errors = errors.drop(error_start)
        state = if scope_errors.any? { |e| e["status"] == "REFUTED" }
                  "REFUTED"
                elsif scope_errors.any? { |e| e["status"] == "UNKNOWN" }
                  "UNKNOWN"
                else
                  "TESTED"
                end
        obligations << obligation("task_scope:#{index}", "all child tasks are joined and handles stay scoped", state)
      end
      private_class_method :check_task_scope

      def effective_provider_effects(provider, providers, stack)
        name = provider.fetch("name")
        return nil if stack.include?(name)
        effects = normalize_effects(provider["effects"] || empty_effects)
        return nil unless effects
        if provider["acquire"] || provider["release"]
          acquire_effects = normalize_effects(provider["acquire_effects"])
          release_effects = normalize_effects(provider["release_effects"])
          return nil unless acquire_effects && release_effects
          merge_effects!(effects, acquire_effects)
          merge_effects!(effects, release_effects)
        end
        Array(provider["needs"]).each do |dependency|
          dep = providers[dependency]
          return nil unless dep
          dep_effects = effective_provider_effects(dep, providers, stack + [name])
          return nil unless dep_effects
          merge_effects!(effects, dep_effects)
        end
        effects
      end
      private_class_method :effective_provider_effects

      def provider_closure(provider, providers, seen = {})
        return [] if seen[provider.fetch("name")]
        seen[provider.fetch("name")] = true
        [provider] + Array(provider["needs"]).flat_map do |name|
          dependency = providers[name]
          dependency ? provider_closure(dependency, providers, seen) : []
        end
      end
      private_class_method :provider_closure

      def authority_effects(provider)
        effects = normalize_effects(provider["effects"] || empty_effects)
        return nil unless effects
        if provider["acquire"] || provider["release"]
          acquire = normalize_effects(provider["acquire_effects"])
          release = normalize_effects(provider["release_effects"])
          return nil unless acquire && release
          merge_effects!(effects, acquire)
          merge_effects!(effects, release)
        end
        operations = provider["operations"] || {}
        return nil unless operations.is_a?(Hash)
        operations.each_value do |operation|
          return nil unless operation.is_a?(Hash)
          operation_effects = normalize_effects(operation["effects"] || empty_effects)
          return nil unless operation_effects
          merge_effects!(effects, operation_effects)
        end
        effects
      end
      private_class_method :authority_effects

      def empty_effects
        { "needs" => [], "reads" => [], "writes" => [], "fails" => [],
          "nondeterministic" => false, "unknown" => false }
      end
      private_class_method :empty_effects

      def merge_effects!(left, right)
        EFFECT_KEYS.each { |key| left[key] |= right.fetch(key) }
        %w[nondeterministic unknown].each { |key| left[key] ||= right.fetch(key) }
        left
      end
      private_class_method :merge_effects!

      def effect_difference(actual, declared)
        EFFECT_KEYS.flat_map { |key| (actual.fetch(key) - declared.fetch(key)).map { |value| "#{key}:#{value}" } } +
          %w[nondeterministic unknown].select { |key| actual.fetch(key) && !declared.fetch(key) }
      end
      private_class_method :effect_difference

      def normalize_effects(effects)
        return nil unless effects.is_a?(Hash)
        normalized = EFFECT_KEYS.to_h do |key|
          list = string_list(effects[key] || [])
          return nil unless list
          [key, list.uniq]
        end
        %w[nondeterministic unknown].each do |key|
          value = effects.fetch(key, false)
          return nil unless [true, false].include?(value)
          normalized[key] = value
        end
        normalized
      end
      private_class_method :normalize_effects

      def canonical_formula(value)
        return nil unless value.is_a?(String) && !value.empty?
        value.gsub(/\s+/, " ").strip
      end
      private_class_method :canonical_formula

      def string_list(value)
        return nil unless value.is_a?(Array) && value.all? { |item| item.is_a?(String) }
        value
      end
      private_class_method :string_list

      def valid_name?(value)
        value.is_a?(String) && value.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
      end
      private_class_method :valid_name?

      def obligation(id, claim, status, note = nil)
        { "id" => id, "claim" => claim, "status" => status,
          "scope" => "normalized declaration manifest", "backend" => "structural",
          "assurance" => "bounded", "basis" => "independent_checker",
          "note" => note }
      end
      private_class_method :obligation

      def issue(code, message, status)
        { "code" => code, "message" => message, "status" => status }
      end
      private_class_method :issue
    end
  end
end
