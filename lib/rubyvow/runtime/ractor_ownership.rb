# frozen_string_literal: true

module RubyVow
  module Runtime
    # Finite ownership traces for RV22. The supplied order is the modeled happens-before order.
    module RactorOwnership
      module_function

      def check(events, bound: nil)
        assumptions = { "memory_model" => "trace order is the supplied happens-before order; mutable objects have exclusive actor rights; immutable objects are shareable; moving a mutable object revokes every sender alias", "fairness" => "none; no liveness claim" }
        unless bound.nil? || (bound.is_a?(Integer) && bound >= 0)
          return result("UNKNOWN", ["RACTOR_TRACE_MALFORMED"], events: events.is_a?(Array) ? events.length : nil, bound: bound, assumptions: assumptions)
        end
        unless events.is_a?(Array) && events.all? { |event| valid_event?(event) }
          return result("UNKNOWN", ["RACTOR_TRACE_MALFORMED"], events: events.is_a?(Array) ? events.length : nil, bound: bound, assumptions: assumptions)
        end
        if !bound.nil? && events.length > bound
          return result("UNKNOWN", ["RACTOR_TRACE_OUT_OF_BOUNDS"], events: events.length, bound: bound, assumptions: assumptions)
        end

        objects = {}
        violations = []
        unknown = false
        events.each_with_index do |event, index|
          actor, op, id = event.values_at("actor", "operation", "object")
          state = objects[id]
          if op == "create"
            if state
              violations << violation("RACTOR_TRACE_MALFORMED", index, id)
              unknown = true
            else
              alias_name = event.fetch("name", id)
              objects[id] = { "shareable" => event["shareable"] == true,
                "aliases" => { [actor, alias_name] => true } }
            end
            next
          end
          unless state
            violations << violation("RACTOR_USE_BEFORE_CREATE", index, id)
            unknown = true
            next
          end
          case op
          when "alias"
            from = [actor, event.fetch("from")]
            to = [actor, event.fetch("name")]
            if state["aliases"][from] != true
              code = state["aliases"].key?(from) ? "RACTOR_USE_AFTER_MOVE" : "RACTOR_ALIAS_NOT_FOUND"
              violations << violation(code, index, id)
            elsif state["aliases"].key?(to)
              violations << violation("RACTOR_TRACE_MALFORMED", index, id)
              unknown = true
            else
              state["aliases"][to] = true
            end
          when "use"
            key = [actor, event.fetch("from", id)]
            unless state["aliases"][key] == true
              code = state["aliases"].key?(key) ? "RACTOR_USE_AFTER_MOVE" : "RACTOR_WRONG_OWNER"
              violations << violation(code, index, id)
            end
          when "send"
            key = [actor, event.fetch("from", id)]
            has_right = state["aliases"][key] == true
            if !has_right
              code = state["aliases"].key?(key) ? "RACTOR_USE_AFTER_MOVE" : "RACTOR_WRONG_OWNER"
              violations << violation(code, index, id)
            elsif event["mode"] == "immutable" && !state["shareable"]
              violations << violation("RACTOR_NON_SHAREABLE_IMMUTABLE_SEND", index, id)
            elsif event["mode"] == "move"
              unless state["shareable"]
                state["aliases"].keys.each { |key| state["aliases"][key] = false if key.first == actor }
              end
              target = [event.fetch("receiver"), event.fetch("name", id)]
              if state["aliases"].key?(target)
                violations << violation("RACTOR_TRACE_MALFORMED", index, id)
                unknown = true
              else
                state["aliases"][target] = true
              end
            else
              target = [event.fetch("receiver"), event.fetch("name", id)]
              if state["aliases"].key?(target)
                violations << violation("RACTOR_TRACE_MALFORMED", index, id)
                unknown = true
              else
                state["aliases"][target] = true
              end
            end
          end
        end
        codes = violations.map { |item| item.fetch("code") }.uniq
        result(unknown ? "UNKNOWN" : violations.empty? ? "PASS" : "REFUTED", codes,
          events: events.length, bound: bound.nil? ? events.length : bound, violations: violations, assumptions: assumptions)
      end

      def compare_cruby
        return { "status" => "UNSUPPORTED", "reason_codes" => ["RACTOR_UNAVAILABLE"], "ruby_version" => RUBY_VERSION } unless defined?(Ractor)
        immutable = [1, 2].freeze
        immutable_result = Ractor.new(immutable) { |value| value.sum }.take
        mutable = [3, 4]
        receiver = Ractor.new { Ractor.receive.length }
        receiver.send(mutable, move: true)
        move_result = receiver.take
        sender_moved_error = begin
          mutable.length
          false
        rescue Ractor::MovedError
          true
        end
        shareable = [5, 6].freeze
        shareable_receiver = Ractor.new { Ractor.receive.sum }
        shareable_receiver.send(shareable, move: true)
        shareable_move_result = shareable_receiver.take
        sender_shareable_still_usable = shareable.sum == 11
        passed = immutable_result == 3 && move_result == 2 && sender_moved_error &&
          shareable_move_result == 11 && sender_shareable_still_usable
        { "status" => passed ? "PASS" : "REFUTED", "ruby_version" => RUBY_VERSION,
          "immutable_result" => immutable_result, "move_result" => move_result,
          "sender_moved_error" => sender_moved_error, "shareable_move_result" => shareable_move_result,
          "sender_shareable_still_usable" => sender_shareable_still_usable,
          "controls" => %w[shareable_immutable_send exclusive_move sender_use_after_move shareable_move_retains_sender_reference] }
      rescue StandardError => error
        { "status" => "UNKNOWN", "ruby_version" => RUBY_VERSION,
          "reason_codes" => ["RACTOR_CONTROL_FAILED"], "error_class" => error.class.name }
      end

      def valid_event?(event)
        return false unless event.is_a?(Hash) && event.keys.all? { |key| %w[actor operation object receiver mode shareable name from].include?(key) }
        actor = event["actor"]; object = event["object"]
        return false unless actor.is_a?(String) && !actor.empty? && object.is_a?(String) && !object.empty?
        case event["operation"]
        when "create"
          event.keys.all? { |key| %w[actor operation object shareable name].include?(key) } &&
            (!event.key?("shareable") || [true, false].include?(event["shareable"])) && optional_name?(event)
        when "alias"
          event.keys.sort == %w[actor from name object operation].sort && nonempty_string?(event["from"]) && nonempty_string?(event["name"])
        when "use"
          event.keys.all? { |key| %w[actor object operation from].include?(key) } && optional_name?(event, "from")
        when "send"
          event.keys.all? { |key| %w[actor operation object receiver mode name from].include?(key) } &&
            nonempty_string?(event["receiver"]) && %w[immutable move].include?(event["mode"]) && optional_name?(event) && optional_name?(event, "from")
        else false
        end
      end
      private_class_method :valid_event?

      def optional_name?(event, key = "name") = !event.key?(key) || nonempty_string?(event[key])
      def nonempty_string?(value) = value.is_a?(String) && !value.empty?
      private_class_method :optional_name?, :nonempty_string?
      def violation(code, index, object) = { "code" => code, "event_index" => index, "object" => object }
      private_class_method :violation
      def result(status, codes, **extra) = { "status" => status, "reason_codes" => codes }.merge(extra.to_h { |key, value| [key.to_s, value] })
      private_class_method :result
    end
  end
end
