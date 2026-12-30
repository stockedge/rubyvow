# frozen_string_literal: true

require "digest"
require "json"

module RubyVow
  module Analysis
    # Bounded checker for finite scheduler traces. It never upgrades a bounded
    # search to an inductive or unbounded proof.
    module TraceProperties
      module_function

      def analyze(input)
        unless input.is_a?(Hash) && input["property"].is_a?(String)
          return result("UNKNOWN", [], [{ "code" => "PROPERTY_INPUT", "message" => "property input must be an object" }])
        end
        case input.fetch("property")
        when "safety" then safety(input)
        when "progress" then progress(input)
        when "conformance" then conformance(input)
        when "linearizability" then linearizability(input)
        else result("UNKNOWN", [], [{ "code" => "PROPERTY_UNSUPPORTED", "message" => "unsupported property" }])
        end
      rescue StandardError => error
        result("UNKNOWN", [], [{ "code" => "PROPERTY_ERROR", "message" => "#{error.class}: #{error.message}" }])
      end

      def safety(input)
        states = input["states"]
        forbidden = input.fetch("forbidden_states", [])
        return result("UNKNOWN", [], [{ "code" => "SAFETY_SHAPE", "message" => "states and forbidden_states must be arrays" }]) unless states.is_a?(Array) && forbidden.is_a?(Array)
        witness = states.each_with_index.find { |state, _index| forbidden.include?(state) }
        if witness
          state, index = witness
          result("REFUTED", [obligation("safety", "all reached states avoid forbidden states", "REFUTED")],
                 [{ "code" => "SAFETY_COUNTEREXAMPLE", "state_index" => index, "state" => state }],
                 "explored_states" => states.length)
        elsif input["depth_complete"] == true
          result("TESTED", [obligation("safety", "all explored states avoid forbidden states", "TESTED")], [],
                 "explored_states" => states.length, "depth_complete" => true)
        else
          result("UNKNOWN", [obligation("safety", "unexplored states may violate the invariant", "UNKNOWN")],
                 [{ "code" => "SAFETY_BOUND", "message" => "reachable-state exploration is incomplete" }],
                 "explored_states" => states.length, "depth_complete" => false)
        end
      end
      private_class_method :safety

      def progress(input)
        events = input["events"]
        bound = input["max_steps"]
        return result("UNKNOWN", [], [{ "code" => "PROGRESS_SHAPE", "message" => "events and positive max_steps are required" }]) unless events.is_a?(Array) && bound.is_a?(Integer) && bound.positive?
        requests = events.each_index.select { |index| events[index].is_a?(Hash) && events[index]["kind"] == "request" }
        failures = []
        requests.each do |start|
          request = events[start]
          response = events.each_index.find do |index|
            index > start && index - start <= bound && events[index].is_a?(Hash) &&
              events[index]["kind"] == "response" && events[index]["id"] == request["id"]
          end
          failures << { "request_index" => start, "id" => request["id"] } unless response
        end
        return result("TESTED", [obligation("progress", "each request receives a response within the finite deadline", "TESTED")], [],
                      "request_count" => requests.length, "max_steps" => bound) if failures.empty?
        if input["depth_complete"] == true
          result("REFUTED", [obligation("progress", "each request receives a response within the finite deadline", "REFUTED")],
                 failures.map { |failure| { "code" => "PROGRESS_COUNTEREXAMPLE" }.merge(failure) },
                 "request_count" => requests.length, "max_steps" => bound)
        else
          result("UNKNOWN", [obligation("progress", "finite trace ended before the search bound", "UNKNOWN")],
                 [{ "code" => "PROGRESS_BOUND", "unanswered" => failures }],
                 "request_count" => requests.length, "max_steps" => bound)
        end
      end
      private_class_method :progress

      def conformance(input)
        model = input["model_trace"]
        observed = input["observed_trace"]
        return result("UNKNOWN", [], [{ "code" => "CONFORMANCE_SHAPE", "message" => "both trace arrays are required" }]) unless model.is_a?(Array) && observed.is_a?(Array)
        if model == observed
          result("TESTED", [obligation("conformance", "observed trace and model trace correspond in both directions", "TESTED")], [],
                 "model_events" => model.length, "observed_events" => observed.length)
        else
          mismatch = (0...[model.length, observed.length].max).find { |index| model[index] != observed[index] }
          result("REFUTED", [obligation("conformance", "observed trace and model trace correspond in both directions", "REFUTED")],
                 [{ "code" => "CONFORMANCE_COUNTEREXAMPLE", "index" => mismatch,
                    "model_event" => model[mismatch], "observed_event" => observed[mismatch] }],
                 "model_events" => model.length, "observed_events" => observed.length)
        end
      end
      private_class_method :conformance

      def linearizability(input)
        history = input["history"]
        initial = input.fetch("initial", 0)
        limit = input.fetch("max_orders", 1000)
        unless history.is_a?(Array) && initial.is_a?(Integer) && limit.is_a?(Integer) && limit.positive?
          return result("UNKNOWN", [], [{ "code" => "LINEAR_HISTORY_SHAPE", "message" => "history, integer initial state, and positive max_orders are required" }])
        end
        if history.length > 8
          return result("UNKNOWN", [], [{ "code" => "LINEAR_HISTORY_BOUND", "message" => "finite permutation checker supports at most eight calls" }],
                        "history_length" => history.length, "max_calls" => 8)
        end
        unless history.all? { |call| call.is_a?(Hash) && call["invoke"].is_a?(Integer) }
          return result("UNKNOWN", [], [{ "code" => "LINEAR_HISTORY_SHAPE", "message" => "each call needs an integer invocation time" }])
        end
        unless history.all? { |call| call["complete"].is_a?(Integer) }
          return result("UNKNOWN", [obligation("linearizability", "every operation has a completion and result", "UNKNOWN")],
                        [{ "code" => "LINEAR_INCOMPLETE_CALL", "message" => "incomplete calls are retained as unknown" }])
        end
        precedence = history.each_index.flat_map do |left|
          history.each_index.filter_map do |right|
            [left, right] if left != right && history[left]["complete"] < history[right]["invoke"]
          end
        end
        explored = 0
        truncated = false
        accepted = nil
        history.each_index.to_a.permutation do |order|
          next unless precedence.all? { |before, after| order.index(before) < order.index(after) }
          if explored >= limit
            truncated = true
            break
          end
          explored += 1
          state = initial
          valid = order.all? do |index|
            call = history[index]
            case call["op"]
            when "increment"
              state += 1
              call["result"] == state
            when "read"
              call["result"] == state
            else
              false
            end
          end
          if valid
            accepted = order
            break
          end
        end
        if accepted
          result("TESTED", [obligation("linearizability", "a sequential history preserves real-time precedence and results", "TESTED")], [],
                 "linearization" => accepted, "orders_explored" => explored)
        elsif truncated
          result("UNKNOWN", [obligation("linearizability", "order search reached its configured bound", "UNKNOWN")],
                 [{ "code" => "LINEAR_SEARCH_TRUNCATED", "orders_explored" => explored }],
                 "orders_explored" => explored, "max_orders" => limit)
        else
          result("REFUTED", [obligation("linearizability", "no legal sequential history matches all completed calls", "REFUTED")],
                 [{ "code" => "LINEAR_COUNTEREXAMPLE", "history" => history }], "orders_explored" => explored)
        end
      end
      private_class_method :linearizability

      def result(status, obligations, errors, extra = {})
        { "schema" => 3, "kind" => "rubyvow_trace_property_analysis", "status" => status,
          "complete" => false, "scope" => "submitted finite scheduler trace",
          "obligations" => obligations, "errors" => errors }.merge(extra)
      end
      private_class_method :result

      def obligation(id, claim, status)
        { "id" => id, "claim" => claim, "status" => status }
      end
      private_class_method :obligation
    end
  end
end
