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
        report = case input.fetch("property")
                 when "safety" then safety(input)
                 when "progress" then progress(input)
                 when "conformance" then conformance(input)
                 when "linearizability" then linearizability(input)
                 else result("UNKNOWN", [], [{ "code" => "PROPERTY_UNSUPPORTED", "message" => "unsupported property" }])
                 end
        report.merge("input_digest" => input_digest(input))
      rescue StandardError => error
        result("UNKNOWN", [], [{ "code" => "PROPERTY_ERROR", "message" => "#{error.class}: #{error.message}" }])
      end

      # Recompute the complete finite analysis from the exact input. This also
      # checks cutoff and pruning records; saved report fields are never trusted.
      def replay(input, saved_report)
        unless saved_report.is_a?(Hash) && saved_report["input_digest"] == input_digest(input)
          return result("REJECTED", [], [{ "code" => "PROPERTY_INPUT_DIGEST_MISMATCH", "message" => "saved property evidence is not bound to these exact inputs" }])
        end
        fresh = analyze(input)
        unless canonical(saved_report) == canonical(fresh)
          return result("REJECTED", [], [{ "code" => "PROPERTY_REPLAY_MISMATCH", "message" => "saved status, cutoff, pruning, or obligations differ from recomputation" }])
        end
        result("REPLAYED", fresh.fetch("obligations"), [], "input_digest" => fresh.fetch("input_digest"),
               "analysis_digest" => Digest::SHA256.hexdigest(JSON.generate(canonical(fresh))))
      rescue StandardError
        result("UNKNOWN", [], [{ "code" => "PROPERTY_REPLAY_ERROR", "message" => "property evidence could not be replayed" }])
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
          result("BOUNDED", [obligation("safety", "the submitted finite state set avoids forbidden states", "BOUNDED")], [],
                 "explored_states" => states.length,
                 "cutoff" => { "kind" => "finite_state_set", "declared_complete" => true,
                               "generalization" => false },
                 "search" => { "domain" => "submitted_states", "fairness" => "not_assumed",
                               "randomized" => false, "pruning" => [] })
        else
          result("UNKNOWN", [obligation("safety", "unexplored states may violate the invariant", "UNKNOWN")],
                 [{ "code" => "SAFETY_BOUND", "message" => "reachable-state exploration is incomplete" }],
                 "explored_states" => states.length,
                 "cutoff" => { "kind" => "finite_state_set", "declared_complete" => false },
                 "search" => { "domain" => "submitted_states", "fairness" => "not_assumed",
                               "randomized" => false, "pruning" => [] })
        end
      end
      private_class_method :safety

      def progress(input)
        events = input["events"]
        bound = input["max_steps"]
        return result("UNKNOWN", [], [{ "code" => "PROGRESS_SHAPE", "message" => "events and positive max_steps are required" }]) unless events.is_a?(Array) && bound.is_a?(Integer) && bound.positive?
        unless events.all? { |event| event.is_a?(Hash) && event["kind"].is_a?(String) }
          return result("UNKNOWN", [], [{ "code" => "PROGRESS_SHAPE", "message" => "each event needs a string kind" }])
        end
        requests = events.each_index.select { |index| events[index]["kind"] == "request" }
        failures = []
        cutoffs = []
        requests.each do |start|
          request = events[start]
          deadline = start + bound
          response = events.each_index.find do |index|
            index > start && index <= deadline &&
              events[index]["kind"] == "response" && events[index]["id"] == request["id"]
          end
          if response
            cutoffs << { "request_index" => start, "deadline_index" => deadline,
                         "response_index" => response, "result" => "within_deadline" }
          elsif events.length - 1 < deadline
            failures << { "request_index" => start, "id" => request["id"], "deadline_index" => deadline }
            cutoffs << { "request_index" => start, "deadline_index" => deadline,
                         "observed_through" => events.length - 1, "result" => "cutoff_before_deadline" }
          else
            failures << { "request_index" => start, "id" => request["id"], "deadline_index" => deadline }
            cutoffs << { "request_index" => start, "deadline_index" => deadline,
                         "observed_through" => events.length - 1, "result" => "deadline_elapsed_without_response" }
          end
        end
        if failures.empty?
          return result("TESTED", [obligation("progress", "each submitted request received a response within the finite deadline", "TESTED")], [],
                        "request_count" => requests.length, "max_steps" => bound,
                        "cutoff" => { "kind" => "per_request_deadline", "checks" => cutoffs },
                        "search" => { "domain" => "event_array_indices", "fairness" => "not_assumed",
                                      "randomized" => false, "pruning" => [] })
        end
        if cutoffs.any? { |cutoff| cutoff["result"] == "cutoff_before_deadline" }
          result("UNKNOWN", [obligation("progress", "finite trace ended before one or more deadlines", "UNKNOWN")],
                 [{ "code" => "PROGRESS_CUTOFF", "unanswered" => failures }],
                 "request_count" => requests.length, "max_steps" => bound,
                 "cutoff" => { "kind" => "per_request_deadline", "checks" => cutoffs },
                 "search" => { "domain" => "event_array_indices", "fairness" => "not_assumed",
                               "randomized" => false, "pruning" => [] })
        else
          result("REFUTED", [obligation("progress", "each request receives a response within the finite deadline", "REFUTED")],
                 failures.map { |failure| { "code" => "PROGRESS_COUNTEREXAMPLE" }.merge(failure) },
                 "request_count" => requests.length, "max_steps" => bound,
                 "cutoff" => { "kind" => "per_request_deadline", "checks" => cutoffs },
                 "search" => { "domain" => "event_array_indices", "fairness" => "not_assumed",
                               "randomized" => false, "pruning" => [] })
        end
      end
      private_class_method :progress

      def conformance(input)
        model = input["model_trace"]
        observed = input["observed_trace"]
        return result("UNKNOWN", [], [{ "code" => "CONFORMANCE_SHAPE", "message" => "both trace arrays are required" }]) unless model.is_a?(Array) && observed.is_a?(Array)
        if model == observed
          result("TESTED", [obligation("conformance", "observed trace and model trace correspond in both directions", "TESTED")], [],
                 "model_events" => model.length, "observed_events" => observed.length,
                 "search" => { "domain" => "submitted_finite_event_lists", "randomized" => false,
                               "pruning" => [] })
        else
          mismatch = (0...[model.length, observed.length].max).find { |index| model[index] != observed[index] }
          result("REFUTED", [obligation("conformance", "observed trace and model trace correspond in both directions", "REFUTED")],
                 [{ "code" => "CONFORMANCE_COUNTEREXAMPLE", "index" => mismatch,
                    "model_event" => model[mismatch], "observed_event" => observed[mismatch] }],
                 "model_events" => model.length, "observed_events" => observed.length,
                 "search" => { "domain" => "submitted_finite_event_lists", "randomized" => false,
                               "pruning" => [] })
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
        all_orders = history.each_index.to_a.permutation.to_a
        eligible_orders = all_orders.select do |order|
          positions = order.each_with_index.to_h
          precedence.all? { |before, after| positions.fetch(before) < positions.fetch(after) }
        end
        pruning = {
          "rule" => "real_time_precedence",
          "precedence_pairs" => precedence,
          "candidate_orders" => all_orders.length,
          "eligible_orders" => eligible_orders.length,
          "pruned_orders" => all_orders.length - eligible_orders.length
        }
        pruning["certificate_digest"] = Digest::SHA256.hexdigest(JSON.generate(pruning))
        explored = 0
        truncated = eligible_orders.length > limit
        accepted = nil
        eligible_orders.first(limit).each do |order|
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
        cutoff = { "kind" => "max_orders", "limit" => limit,
                   "eligible_orders" => eligible_orders.length, "checked_orders" => explored,
                   "search_exhausted" => !truncated }
        search = { "domain" => "all_permutations_of_completed_calls", "fairness" => "not_applicable",
                   "randomized" => false, "max_calls" => 8, "pruning_rule" => "real_time_precedence" }
        if accepted
          result("TESTED", [obligation("linearizability", "a sequential history preserves real-time precedence and results", "TESTED")], [],
                 "linearization" => accepted, "orders_explored" => explored,
                 "cutoff" => cutoff, "pruning" => pruning, "search" => search)
        elsif truncated
          result("UNKNOWN", [obligation("linearizability", "order search reached its configured bound", "UNKNOWN")],
                 [{ "code" => "LINEAR_SEARCH_TRUNCATED", "orders_explored" => explored }],
                 "orders_explored" => explored, "max_orders" => limit,
                 "cutoff" => cutoff, "pruning" => pruning, "search" => search)
        else
          result("REFUTED", [obligation("linearizability", "no legal sequential history matches all completed calls", "REFUTED")],
                 [{ "code" => "LINEAR_COUNTEREXAMPLE", "history" => history }], "orders_explored" => explored,
                 "cutoff" => cutoff, "pruning" => pruning, "search" => search)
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

      def input_digest(input)
        Digest::SHA256.hexdigest(JSON.generate(canonical(input)))
      end
      private_class_method :input_digest

      def canonical(value)
        case value
        when Hash then value.keys.sort_by(&:to_s).to_h { |key| [key, canonical(value.fetch(key))] }
        when Array then value.map { |item| canonical(item) }
        else value
        end
      end
      private_class_method :canonical
    end
  end
end
