# frozen_string_literal: true

require "thread"
require "timeout"

module RubyVow
  module Runtime
    # Small explicit event models for the RV22 finite concurrency subset.
    # These results describe the submitted event streams; they do not claim to
    # enumerate arbitrary CRuby schedules or establish fairness.
    module ConcurrencyModel
      module_function

      def interleavings(streams, limit:)
        unless streams.is_a?(Hash) && !streams.empty? && limit.is_a?(Integer) && limit.positive? &&
            streams.all? { |actor, events| actor.is_a?(String) && events.is_a?(Array) }
          return { "status" => "UNKNOWN", "complete" => false, "reason_codes" => ["SCHEDULE_INPUT_INVALID"], "schedules" => [] }
        end
        actors = streams.keys.sort
        normalized = streams.transform_values do |events|
          events.map(&:to_s)
        end
        schedules = []
        truncated = false
        visit = nil
        visit = lambda do |offsets, prefix|
          if offsets.all? { |actor, index| index == normalized.fetch(actor).length }
            if schedules.length == limit
              truncated = true
              next
            end
            schedules << prefix
            next
          end
          actors.each do |actor|
            index = offsets.fetch(actor)
            next if index >= normalized.fetch(actor).length
            event = { "actor" => actor, "operation" => normalized.fetch(actor).fetch(index) }
            next_offsets = offsets.merge(actor => index + 1)
            visit.call(next_offsets, prefix + [event])
            break if truncated
          end
        end
        visit.call(actors.to_h { |actor| [actor, 0] }, [])
        { "status" => truncated ? "UNKNOWN:SEARCH_TRUNCATED" : "COMPLETE", "complete" => !truncated,
          "explored" => schedules.length, "limit" => limit, "schedules" => schedules,
          "reason_codes" => truncated ? ["SCHEDULE_SEARCH_TRUNCATED"] : [] }
      end

      def replay_increment(schedule)
        unless schedule.is_a?(Array) && schedule.all? do |event|
          event.is_a?(Hash) && event["actor"].is_a?(String) && %w[read write].include?(event["operation"])
        end
          return { "status" => "REJECTED", "reason_codes" => ["INCREMENT_TRACE_INVALID"] }
        end
        counter = 0
        observed = {}
        schedule.each do |event|
          case event.fetch("operation")
          when "read"
            return { "status" => "REJECTED", "reason_codes" => ["READ_DUPLICATE"] } if observed.key?(event.fetch("actor"))
            observed[event.fetch("actor")] = counter
          when "write"
            actor = event.fetch("actor")
            return { "status" => "REJECTED", "reason_codes" => ["WRITE_WITHOUT_READ"] } unless observed.key?(actor)
            counter = observed.delete(actor) + 1
          end
        end
        return { "status" => "REJECTED", "reason_codes" => ["INCREMENT_TRACE_INCOMPLETE"] } unless observed.empty?
        { "status" => "REPLAYED", "value" => counter, "actors" => schedule.map { |event| event.fetch("actor") }.uniq.length,
          "lost_update" => counter < schedule.map { |event| event.fetch("actor") }.uniq.length }
      end

      def compare_replay(expected:, observed:)
        return { "status" => "UNKNOWN", "all_events_consumed" => false,
          "reason_codes" => ["COUNTEREXAMPLE_REPLAY_DIVERGED"] } unless expected == observed
        result = replay_increment(observed)
        result.merge("all_events_consumed" => true)
      end

      # Executes the event witness with real Ruby threads while granting one
      # operation at a time. This preserves a specific schedule without relying
      # on the host scheduler to happen to produce it.
      def replay_increment_in_threads(expected, timeout_seconds: 5)
        modeled = replay_increment(expected)
        return modeled unless modeled["status"] == "REPLAYED"
        unless timeout_seconds.is_a?(Numeric) && timeout_seconds.positive?
          return { "status" => "REJECTED", "reason_codes" => ["THREAD_REPLAY_TIMEOUT_INVALID"] }
        end

        actors = expected.map { |event| event.fetch("actor") }.uniq
        steps = actors.to_h { |actor| [actor, Queue.new] }
        acknowledgements = actors.to_h { |actor| [actor, Queue.new] }
        observed_events = Queue.new
        counter = 0
        workers = actors.to_h do |actor|
          [actor, Thread.new do
            previous = nil
            loop do
              operation = Timeout.timeout(timeout_seconds, Timeout::Error, "thread replay step timeout") { steps.fetch(actor).pop }
              case operation
              when "read"
                previous = counter
              when "write"
                raise ArgumentError, "thread replay write without read" if previous.nil?
                counter = previous + 1
                previous = nil
              end
              event = { "actor" => actor, "operation" => operation }
              observed_events << event
              acknowledgements.fetch(actor) << true
            end
          end]
        end
        observed = expected.map do |event|
          actor = event.fetch("actor")
          steps.fetch(actor) << event.fetch("operation")
          Timeout.timeout(timeout_seconds, Timeout::Error, "thread replay acknowledgement timeout") do
            acknowledgements.fetch(actor).pop
            observed_events.pop
          end
        end
        result = compare_replay(expected: expected, observed: observed)
        result.merge("events" => observed, "shared_value" => counter,
          "synchronization" => audit_shared_accesses(observed.map { |event| event.merge("location" => "counter") }))
      rescue Timeout::Error, ArgumentError
        { "status" => "UNKNOWN", "reason_codes" => ["THREAD_COUNTEREXAMPLE_REPLAY_FAILED"] }
      ensure
        workers&.each_value(&:kill)
        workers&.each_value(&:join)
      end

      def audit_shared_accesses(accesses)
        unless accesses.is_a?(Array) && accesses.all? do |event|
          event.is_a?(Hash) && event["location"].is_a?(String) && event["actor"].is_a?(String) &&
            %w[read write].include?(event["operation"]) && (event["lock"].nil? || event["lock"].is_a?(String))
        end
          return { "status" => "UNKNOWN", "reason_codes" => ["ACCESS_TRACE_INVALID"], "violations" => [] }
        end
        violations = accesses.group_by { |event| event.fetch("location") }.flat_map do |location, events|
          next [] if events.map { |event| event.fetch("actor") }.uniq.length < 2
          next [] unless events.any? { |event| event.fetch("operation") == "write" }
          locks = events.map { |event| event["lock"] }.uniq
          if locks.include?(nil)
            [{ "code" => "UNPROTECTED_SHARED_ACCESS", "location" => location }]
          elsif locks.length > 1
            [{ "code" => "NON_UNIQUE_SYNCHRONIZATION", "location" => location, "locks" => locks.sort }]
          else
            []
          end
        end
        { "status" => violations.empty? ? "PASS" : "REFUTED", "violations" => violations,
          "reason_codes" => violations.map { |item| item.fetch("code") } }
      end

      def lock_order_cycle(events)
        return { "status" => "UNKNOWN", "reason_codes" => ["LOCK_TRACE_INVALID"] } unless events.is_a?(Array)
        held_by_lock = {}
        held_by_actor = Hash.new { |hash, actor| hash[actor] = [] }
        wait_for = {}
        lock_order = Hash.new { |hash, lock| hash[lock] = [] }
        events.each do |event|
          return { "status" => "UNKNOWN", "reason_codes" => ["LOCK_TRACE_INVALID"] } unless
            event.is_a?(Hash) && event["actor"].is_a?(String) && event["lock"].is_a?(String) &&
            %w[acquire request release].include?(event["operation"])
          actor = event.fetch("actor")
          lock = event.fetch("lock")
          case event.fetch("operation")
          when "acquire"
            return { "status" => "UNKNOWN", "reason_codes" => ["LOCK_TRACE_INVALID"] } if held_by_actor[actor].include?(lock)
            return { "status" => "UNKNOWN", "reason_codes" => ["LOCK_TRACE_INVALID"] } if held_by_lock.key?(lock)
            held_by_actor[actor].each { |prior| lock_order[prior] << lock unless lock_order[prior].include?(lock) }
            held_by_lock[lock] = actor
            held_by_actor[actor] << lock
            wait_for.delete(actor)
          when "request"
            owner = held_by_lock[lock]
            return { "status" => "UNKNOWN", "reason_codes" => ["LOCK_TRACE_INVALID"] } unless owner && owner != actor && !held_by_actor[actor].empty?
            wait_for[actor] = owner
          when "release"
            return { "status" => "UNKNOWN", "reason_codes" => ["LOCK_TRACE_INVALID"] } unless held_by_lock[lock] == actor
            held_by_lock.delete(lock)
            held_by_actor[actor].delete(lock)
            wait_for.delete_if { |_waiter, owner| owner == actor }
          end
        end
        wait_cycle = find_cycle(wait_for.transform_values { |owner| [owner] })
        order_cycle = find_cycle(lock_order)
        cycle = wait_cycle || order_cycle
        { "status" => cycle ? "REFUTED" : "PASS", "cycle" => cycle,
          "reason_codes" => cycle ? ["LOCK_ORDER_CYCLE"] : [] }
      end

      def find_cycle(graph)
        graph.each_key do |start|
          path = []
          visiting = {}
          visit = lambda do |node|
            if visiting.key?(node)
              index = path.index(node)
              next path[index..] + [node]
            end
            path << node
            visiting[node] = true
            cycle = nil
            graph.fetch(node, []).each do |neighbor|
              cycle = visit.call(neighbor)
              break if cycle
            end
            return cycle if cycle
            path.pop
            visiting.delete(node)
            nil
          end
          cycle = visit.call(start)
          return cycle if cycle
        end
        nil
      end
      private_class_method :find_cycle
    end
  end
end
