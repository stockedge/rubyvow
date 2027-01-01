# frozen_string_literal: true

require "digest"
require "json"

module RubyVow
  module Analysis
    # A bounded ownership and loan checker over normalized reference-graph IR.
    # It does not infer ownership from ordinary Ruby syntax. Inputs must come
    # from an explicitly typed/lowered source representation.
    module Ownership
      module_function

      def analyze(program)
        unless program.is_a?(Hash) && program["events"].is_a?(Array)
          return result("UNKNOWN", [], [{ "code" => "OWNERSHIP_IR_SHAPE", "message" => "expected an object with an events array" }])
        end
        state = State.new
        program.fetch("events").each_with_index do |event, index|
          state.apply(event, [index])
        end
        state.finish
        status = if state.errors.any? { |error| error["status"] == "REFUTED" }
                   "REFUTED"
                 elsif state.errors.any?
                   "UNKNOWN"
                 else
                   "TESTED"
                 end
        result(status, state.obligations, state.errors,
               "graph_digest" => Digest::SHA256.hexdigest(JSON.generate(state.graph_summary)))
      rescue StandardError => error
        result("UNKNOWN", [], [{ "code" => "OWNERSHIP_ANALYSIS_ERROR", "message" => "#{error.class}: #{error.message}" }])
      end

      def result(status, obligations, errors, extra = {})
        { "schema" => 1, "kind" => "rubyvow_ownership_ir", "status" => status,
          "complete" => false, "scope" => "normalized typed reference graph and explicit loan events",
          "obligations" => obligations, "errors" => errors }.merge(extra)
      end
      private_class_method :result

      class State
        attr_reader :obligations, :errors, :graph_summary

        def initialize
          @bindings = {}
          @objects = {}
          @loans = {}
          @obligations = []
          @errors = []
          @next_id = 0
          @pending_exit = nil
          @borrow_scope_depth = 0
          @rescue_scope_depth = 0
        end

        def apply(event, path)
          return if @pending_exit
          unless event.is_a?(Hash) && event["op"].is_a?(String)
            issue("OWNERSHIP_EVENT_SHAPE", "malformed ownership event", "UNKNOWN", path)
            return
          end
          case event["op"]
          when "construct" then construct(event, path)
          when "owned_parameter" then owned_parameter(event, path)
          when "readonly_parameter" then readonly_parameter(event, path)
          when "alias" then alias_ref(event, path)
          when "move" then move(event, path)
          when "move_out" then move_out(event, path)
          when "deep_copy" then deep_copy(event, path)
          when "borrow" then borrow(event, path)
          when "end_borrow" then end_borrow(event, path)
          when "borrow_scope" then borrow_scope(event, path)
          when "read" then read(event, path)
          when "write" then write(event, path)
          when "capture" then capture(event, path)
          when "external_alias" then external_alias(event, path)
          when "drop" then drop(event, path)
          when "raise" then terminate(path, exceptional: true, exception: event["exception"] || "RuntimeError")
          when "return" then terminate(path)
          when "rescue_scope" then rescue_scope(event, path)
          else issue("OWNERSHIP_EVENT_UNKNOWN", "unsupported ownership event #{event['op']}", "UNKNOWN", path)
          end
        end

        def finish
          @loans.each_value { |loan| issue("LOAN_LEAK", "loan #{loan[:id]} remains open at function exit", "REFUTED", loan[:path]) }
          exceptional_unwind = @pending_exit.is_a?(Hash) && @pending_exit[:kind] == :raise
          @bindings.each do |name, binding|
            next unless binding[:owner]
            if exceptional_unwind
              @obligations << obligation("exception_scope_exit:#{name}",
                "owned local leaves the function frame on unhandled exceptional exit", "TESTED", binding[:path])
              next
            end
            issue("OWNED_VALUE_LEAK", "owned value #{name} has no move or terminal disposition", "UNKNOWN", binding[:path])
          end
          @graph_summary = { "objects" => @objects.keys.sort, "bindings" => @bindings.transform_values { |binding| binding.slice(:object, :owner, :loan) } }
        end

        private

        def construct(event, path)
          name = event["name"]
          return issue("OWNERSHIP_BINDING", "construct needs an unused binding", "REFUTED", path) unless fresh_binding?(name)
          value = event["value"]
          return issue("OWNERSHIP_TYPE", "owned value must be a Hash or Array", "REFUTED", path) unless value.is_a?(Hash) || value.is_a?(Array)
          object = build_object(value)
          @bindings[name] = { object: object, owner: true, path: path }
          @obligations << obligation("construct:#{name}", "fresh graph establishes unique ownership", "TESTED", path)
        end

        def owned_parameter(event, path)
          name = event["name"]
          value = event["value"]
          unless event["declared_owned"] == true && fresh_binding?(name) && (value.is_a?(Hash) || value.is_a?(Array))
            return issue("OWNED_PARAMETER_UNVERIFIED", "owned parameter needs a declared owned type and supported graph shape", "UNKNOWN", path)
          end
          object = build_object(value)
          @bindings[name] = { object: object, owner: true, opaque_shape: event["opaque_shape"] == true,
                              path: path, assumption: "owned parameter type" }
          @obligations << obligation("owned_parameter:#{name}", "declared owned parameter grants exclusive graph authority", "TESTED", path)
        end

        def readonly_parameter(event, path)
          name = event["name"]
          value = event["value"]
          unless %w[readonly immutable].include?(event["mode"]) && fresh_binding?(name) && (value.is_a?(Hash) || value.is_a?(Array))
            return issue("READONLY_PARAMETER_SHAPE", "readonly parameter needs a supported graph shape", "UNKNOWN", path)
          end
          object = build_object(value)
          @bindings[name] = { object: object, owner: false, readonly: true, immutable: event["mode"] == "immutable",
                              opaque_shape: event["opaque_shape"] == true, path: path,
                              assumption: "#{event['mode']} parameter type" }
          @obligations << obligation("readonly_parameter:#{name}", "#{event['mode']} parameter cannot mutate its reachable graph", "TESTED", path)
        end

        def alias_ref(event, path)
          source = binding(event["from"], path)
          return unless source
          return issue("OWNERSHIP_GRAPH_SHAPE_UNKNOWN", "nested alias shape is not known for this typed parameter", "UNKNOWN", path) if source[:opaque_shape]
          return issue("UNBORROWED_ALIAS", "alias creation requires an active loan view", "REFUTED", path) unless source[:loan] && @loans.key?(source[:loan])
          target = event["name"]
          return issue("OWNERSHIP_BINDING", "alias needs an unused binding", "REFUTED", path) unless fresh_binding?(target)
          object = follow_path(source[:object], event["path"] || [], path)
          return unless object
          @bindings[target] = { object: object, owner: false, loan: source[:loan], borrow_mode: source[:borrow_mode], path: path }
          @obligations << obligation("alias:#{target}", "alias points into the tracked object graph", "TESTED", path)
        end

        def move(event, path)
          from = event["from"]
          target = event["to"]
          source = binding(from, path)
          return unless source
          return issue("MOVE_REQUIRES_OWNER", "#{from} does not own the reference graph", "REFUTED", path) unless source[:owner]
          return issue("MOVE_WITH_ACTIVE_LOAN", "cannot move #{from} while a loan is active", "REFUTED", path) if active_loans_for(source[:object]).any?
          return issue("OWNERSHIP_BINDING", "move needs an unused target binding", "REFUTED", path) unless fresh_binding?(target)
          @bindings.delete(from)
          @bindings[target] = source.merge(path: path)
          @obligations << obligation("move:#{from}->#{target}", "ownership transfers and source binding is invalidated", "TESTED", path)
        end

        def move_out(event, path)
          from = event["from"]
          source = binding(from, path)
          return unless source
          return issue("MOVE_REQUIRES_OWNER", "#{from} does not own the reference graph", "REFUTED", path) unless source[:owner]
          return issue("MOVE_WITH_ACTIVE_LOAN", "cannot move #{from} while a loan is active", "REFUTED", path) if active_loans_for(source[:object]).any?
          @bindings.delete(from)
          @obligations << obligation("move_out:#{from}", "ownership transfers to a checked owned parameter and the source is invalidated", "TESTED", path)
        end

        def deep_copy(event, path)
          source = binding(event["from"], path)
          return unless source
          return issue("DEEP_COPY_SHAPE_UNKNOWN", "cannot validate a deep copy of an opaque typed parameter graph", "UNKNOWN", path) if source[:opaque_shape]
          target = event["to"]
          return issue("OWNERSHIP_BINDING", "deep copy needs an unused target binding", "REFUTED", path) unless fresh_binding?(target)
          cloned, mapping = clone_object(source[:object], {})
          original_graph = reachable(source[:object])
          cloned_graph = reachable(cloned)
          unless (original_graph & cloned_graph).empty? && mapping.length == original_graph.length
            return issue("DEEP_COPY_ALIAS", "deep copy shares mutable identities with its source", "REFUTED", path)
          end
          @bindings[target] = { object: cloned, owner: true, path: path }
          @obligations << obligation("deep_copy:#{target}", "deep copy owns a disjoint mutable graph", "TESTED", path)
        end

        def borrow(event, path)
          source = binding(event["from"], path)
          return unless source
          mode = event["mode"]
          loan_id = event["loan"]
          view = event["as"]
          return issue("LOAN_MODE", "borrow mode must be shared or mutable", "REFUTED", path) unless %w[shared mutable].include?(mode)
          return issue("READONLY_MUTABLE_BORROW", "readonly and immutable bindings cannot create a mutable loan", "REFUTED", path) if source[:readonly] && mode == "mutable"
          return issue("LOAN_BINDING", "loan id or view binding is invalid", "REFUTED", path) unless loan_id.is_a?(String) && !loan_id.empty? && !@loans.key?(loan_id) && fresh_binding?(view)
          if source[:borrow_mode] == "shared" && mode == "mutable"
            return issue("LOAN_UPGRADE", "shared loan cannot be upgraded to mutable", "REFUTED", path)
          end
          conflicts = active_loans_for(source[:object]).any? { |loan| mode == "mutable" || loan[:mode] == "mutable" }
          return issue("LOAN_CONFLICT", "#{mode} loan conflicts with an active loan", "REFUTED", path) if conflicts
          @loans[loan_id] = { id: loan_id, object: source[:object], mode: mode, view: view, path: path }
          @bindings[view] = { object: source[:object], owner: false, loan: loan_id, borrow_mode: mode, path: path }
          @obligations << obligation("borrow:#{loan_id}", "#{mode} loan is exclusive where required", "TESTED", path)
        end

        def end_borrow(event, path)
          loan_id = event["loan"]
          loan = @loans.delete(loan_id)
          return issue("LOAN_DOUBLE_END", "loan #{loan_id.inspect} is not active", "REFUTED", path) unless loan
          @bindings.delete_if { |_name, binding| binding[:loan] == loan_id }
          @obligations << obligation("end_borrow:#{loan_id}", "loan ends and its view becomes unusable", "TESTED", path)
        end

        def borrow_scope(event, path)
          loan_id = event["loan"]
          borrow({ "op" => "borrow", "from" => event["from"], "mode" => event["mode"], "loan" => loan_id, "as" => event["as"] }, path)
          return unless @loans.key?(loan_id)
          @borrow_scope_depth += 1
          begin
            Array(event["events"]).each_with_index do |nested, index|
              break if @pending_exit
              if nested.is_a?(Hash) && nested["op"] == "raise"
                @obligations << obligation("exception:#{loan_id}", "exceptional exit unwinds the active loan", "TESTED", path + [index])
                @pending_exit = { kind: :raise, exception: nested["exception"] || "RuntimeError" }
                break
              end
              apply(nested, path + [index])
            end
          ensure
            end_borrow({ "loan" => loan_id }, path + ["ensure"])
            @borrow_scope_depth -= 1
          end
        end

        def terminate(path, exceptional: false, exception: "RuntimeError")
          if @borrow_scope_depth.zero? && @rescue_scope_depth.zero?
            @loans.keys.each do |loan_id|
              if exceptional
                @obligations << obligation("exception:#{loan_id}", "exceptional exit unwinds the active loan", "TESTED", path)
              end
              end_borrow({ "loan" => loan_id }, path + ["exit"])
            end
          end
          @pending_exit = exceptional ? { kind: :raise, exception: exception } : :return
        end

        def rescue_scope(event, path)
          @rescue_scope_depth += 1
          begin
            apply_sequence(event["events"], path + ["body"])
            exit_kind = @pending_exit
            if exit_kind.is_a?(Hash) && exit_kind[:kind] == :raise && event["rescue_events"].is_a?(Array)
              rescue_classes = Array(event["rescue_classes"] || ["StandardError"])
              if rescue_classes.any? { |klass| exception_matches?(exit_kind[:exception], klass) }
                @pending_exit = nil
                apply_sequence(event["rescue_events"], path + ["rescue"])
                exit_kind = @pending_exit
              end
            end
            ensure_events = event["ensure_events"]
            if ensure_events.is_a?(Array)
              @pending_exit = nil
              apply_sequence(ensure_events, path + ["ensure"])
              exit_kind = @pending_exit || exit_kind
            end
            @pending_exit = exit_kind
          ensure
            @rescue_scope_depth -= 1
            if @rescue_scope_depth.zero? && @borrow_scope_depth.zero? && @pending_exit
              exceptional = @pending_exit.is_a?(Hash) && @pending_exit[:kind] == :raise
              @loans.keys.each do |loan_id|
                @obligations << obligation("exception:#{loan_id}", "exceptional exit unwinds the active loan", "TESTED", path) if exceptional
                end_borrow({ "loan" => loan_id }, path + ["exit"])
              end
            end
          end
        end

        def exception_matches?(raised, rescued)
          return false unless raised.is_a?(String) && rescued.is_a?(String)
          parents = {
            "RuntimeError" => "StandardError", "ArgumentError" => "StandardError",
            "TypeError" => "StandardError", "IndexError" => "StandardError",
            "KeyError" => "IndexError", "NameError" => "StandardError",
            "NoMethodError" => "NameError", "ZeroDivisionError" => "StandardError",
            "StandardError" => "Exception", "Exception" => "Object"
          }
          klass = raised
          while klass
            return true if klass == rescued
            klass = parents[klass]
          end
          false
        end

        def apply_sequence(events, path)
          Array(events).each_with_index do |nested, index|
            break if @pending_exit
            apply(nested, path + [index])
          end
        end

        def read(event, path)
          ref = binding(event["name"], path)
          return unless ref
          if active_loans_for(ref[:object]).any? { |loan| loan[:mode] == "mutable" && loan[:id] != ref[:loan] }
            return issue("LOAN_CONFLICT", "read conflicts with an exclusive mutable loan", "REFUTED", path)
          end
          @obligations << obligation("read:#{event['name']}", "read is permitted under the active loan mode", "TESTED", path)
        end

        def write(event, path)
          ref = binding(event["name"], path)
          return unless ref
          return issue("IMMUTABLE_WRITE", "cannot mutate a transitively immutable value", "REFUTED", path) if ref[:immutable]
          loans = active_loans_for(ref[:object])
          permitted = ref[:borrow_mode] == "mutable" && ref[:loan] && loans.any? { |loan| loan[:id] == ref[:loan] && loan[:mode] == "mutable" } && loans.length == 1
          if loans.any? && !permitted
            return issue("LOAN_CONFLICT", "write conflicts with an active loan", "REFUTED", path)
          end
          unless ref[:owner] || permitted
            return issue("WRITE_WITHOUT_OWNERSHIP", "write requires the owner or its unique mutable loan", "REFUTED", path)
          end
          @obligations << obligation("write:#{event['name']}", "write has exclusive access", "TESTED", path)
        end

        def capture(event, path)
          ref = binding(event["name"], path)
          return unless ref
          return issue("CLOSURE_ESCAPE", "borrowed reference #{event['name']} escapes into a closure", "REFUTED", path) if ref[:loan]
          @obligations << obligation("capture:#{event['name']}", "capture does not retain a loan view", "TESTED", path)
        end

        def external_alias(event, path)
          ref = binding(event["name"], path)
          return unless ref
          contract_id = event["contract_id"]
          trusted = event["trusted"] == true && contract_id.is_a?(String) && !contract_id.empty?
          return issue("UNTRUSTED_EXTERNAL_ALIAS", "external aliasing behavior is uncontracted", "UNKNOWN", path) unless trusted
          issue("EXTERNAL_ALIAS_UNSUPPORTED", "trusted external alias transfer is not modeled by this IR", "UNKNOWN", path)
        end

        def drop(event, path)
          name = event["name"]
          ref = binding(name, path)
          return unless ref
          return issue("DROP_REQUIRES_OWNER", "only an owned binding can be dropped", "REFUTED", path) unless ref[:owner]
          return issue("DROP_WITH_ACTIVE_LOAN", "cannot drop #{name} while a loan is active", "REFUTED", path) if active_loans_for(ref[:object]).any?
          @bindings.delete(name)
          @obligations << obligation("drop:#{name}", "owned value reaches an explicit terminal disposition", "TESTED", path)
        end

        def build_object(value)
          @next_id += 1
          id = "o#{@next_id}"
          children = case value
                     when Hash then value.to_h { |key, item| [key.to_s, build_value(item)] }
                     when Array then value.each_with_index.map { |item, index| [index, build_value(item)] }.to_h
                     end
          @objects[id] = children
          id
        end

        def build_value(value)
          (value.is_a?(Hash) || value.is_a?(Array)) ? { "ref" => build_object(value) } : { "value" => value }
        end

        def clone_object(id, mapping)
          return [mapping.fetch(id), mapping] if mapping.key?(id)
          @next_id += 1
          clone_id = "o#{@next_id}"
          mapping[id] = clone_id
          @objects[clone_id] = {}
          @objects.fetch(id).each do |key, value|
            @objects[clone_id][key] = value.key?("ref") ? { "ref" => clone_object(value.fetch("ref"), mapping).first } : value.dup
          end
          [clone_id, mapping]
        end

        def reachable(root)
          found = []
          visit = lambda do |id|
            return if found.include?(id)
            found << id
            @objects.fetch(id).each_value do |value|
              visit.call(value.fetch("ref")) if value.key?("ref")
            end
          end
          visit.call(root)
          found
        end

        def follow_path(root, parts, path)
          current = root
          parts.each do |part|
            child = @objects.fetch(current)[part.to_s] || @objects.fetch(current)[part]
            unless child && child.key?("ref")
              issue("ALIAS_PATH", "alias path does not identify a nested mutable object", "REFUTED", path)
              return nil
            end
            current = child.fetch("ref")
          end
          current
        end

        def binding(name, path)
          ref = @bindings[name]
          return ref if ref
          issue("USE_AFTER_MOVE_OR_SCOPE", "binding #{name.inspect} is unavailable", "REFUTED", path)
          nil
        end

        def fresh_binding?(name)
          name.is_a?(String) && !name.empty? && !@bindings.key?(name)
        end

        def active_loans_for(object)
          @loans.values.select do |loan|
            loan[:object] == object || reachable(loan[:object]).include?(object) || reachable(object).include?(loan[:object])
          end
        end

        def issue(code, message, status, path)
          @errors << { "code" => code, "message" => message, "status" => status, "path" => path }
          @obligations << obligation(code.downcase, message, status, path)
          nil
        end

        def obligation(id, claim, status, path)
          { "id" => id, "claim" => claim, "status" => status, "path" => path }
        end
      end
      private_constant :State
    end
  end
end
