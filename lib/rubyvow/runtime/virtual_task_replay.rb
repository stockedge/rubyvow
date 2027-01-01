# frozen_string_literal: true

require "digest"
require "json"
require_relative "tasks"

module RubyVow
  module Runtime
    # Deterministic replay for a bounded declarative task/service subset.
    # Service responses are fixtures; this runtime never performs external I/O.
    module VirtualTaskReplay
      module_function

      def capture(program_bytes:, inputs:, responses:, tasks:, choices: [], max_events: 100)
        error = validate(program_bytes, inputs, responses, tasks, choices, max_events)
        return rejected("VIRTUAL_TASK_SCENARIO_INVALID", error) if error

        scheduler = VirtualScheduler.new(program_digest: Digest::SHA256.hexdigest(program_bytes), seed: 0,
                                         max_events: max_events, choices: choices)
        tasks.each_with_index do |task, generation|
          id = task.fetch("id")
          scheduler.schedule(time: 0, kind: "fork", payload: { "task" => id, "generation" => generation })
          task.fetch("steps").each_with_index do |step, index|
            op = step.fetch("op")
            return rejected("VIRTUAL_EXTERNAL_EFFECT", "external I/O is outside the deterministic modeled subset") if op == "external_io"
            payload = { "task" => id, "step" => index }
            case op
            when "input"
              key = step.fetch("key")
              payload.merge!("key" => key, "value" => inputs.fetch(key))
            when "service"
              key = step.fetch("response_key")
              payload.merge!("service" => step.fetch("service"), "operation" => step.fetch("operation"),
                             "request" => step["request"], "response_key" => key, "response" => responses.fetch(key))
            end
            scheduler.schedule(time: step.fetch("time"), kind: op, payload: payload)
          end
          scheduler.schedule(time: task.fetch("finish_time"), kind: "join", payload: { "task" => id })
        end
        result = scheduler.run
        return result unless result.fetch("status") == "TESTED"
        return rejected("VIRTUAL_TASK_CAUSALITY", "selected event order violates fork, task-step, or join order") unless causal_trace?(result.fetch("trace"), tasks)
        return rejected("VIRTUAL_TASK_CAUSALITY", "selected event order violates fork, task-step, or join order") unless causal_trace?(result.fetch("trace"), tasks)
        {
          "schema" => 1, "kind" => "rubyvow_virtual_task_run", "status" => "TESTED",
          "complete" => false, "schedule_complete" => true,
          "program_digest" => Digest::SHA256.hexdigest(program_bytes),
          "inputs_digest" => digest(inputs), "responses_digest" => digest(responses),
          "inputs" => copy(inputs), "responses" => copy(responses), "tasks" => copy(tasks),
          "choices" => choices.dup, "max_events" => max_events, "trace" => result.fetch("trace"),
          "scheduler" => "virtual_event_queue", "external_effects" => []
        }
      rescue KeyError, ArgumentError => error
        rejected("VIRTUAL_TASK_SCENARIO_INVALID", error.message)
      end

      def replay(program_bytes:, inputs:, responses:, tasks:, saved:, choices: [], max_events: 100)
        valid_receipt = saved.is_a?(Hash) && saved["schema"] == 1 && saved["kind"] == "rubyvow_virtual_task_run" &&
          saved["status"] == "TESTED" && saved["complete"] == false && saved["schedule_complete"] == true &&
          saved["scheduler"] == "virtual_event_queue" && saved["external_effects"] == [] &&
          saved["trace"].is_a?(Array) && saved["inputs_digest"] == digest(inputs) && saved["responses_digest"] == digest(responses)
        return rejected("VIRTUAL_TASK_RECEIPT_INVALID", "virtual task receipt identity or fixture digests are invalid") unless valid_receipt

        current = capture(program_bytes: program_bytes, inputs: inputs, responses: responses, tasks: tasks,
                          choices: choices, max_events: max_events)
        return current unless current["status"] == "TESTED"
        fields = %w[program_digest inputs_digest responses_digest inputs responses tasks choices max_events trace]
        return rejected("VIRTUAL_TASK_TRACE_DIVERGED", "saved virtual task/service history differs from replay") unless
          fields.all? { |field| saved[field] == current[field] }
        { "schema" => 1, "kind" => "rubyvow_virtual_task_replay", "status" => "REPLAYED", "complete" => false,
          "all_events_consumed" => true, "all_tasks_joined" => true, "program_digest" => current.fetch("program_digest"),
          "event_count" => current.fetch("trace").length, "scheduler" => "virtual_event_queue" }
      end

      def validate(program, inputs, responses, tasks, choices, max_events)
        return "program_bytes must be a nonempty String" unless program.is_a?(String) && !program.empty?
        return "inputs and responses must be Hashes" unless inputs.is_a?(Hash) && responses.is_a?(Hash)
        return "tasks must be a nonempty Array" unless tasks.is_a?(Array) && !tasks.empty?
        return "choices must be integer indices" unless choices.is_a?(Array) && choices.all? { |n| n.is_a?(Integer) }
        return "max_events must be positive" unless max_events.is_a?(Integer) && max_events.positive?
        ids = tasks.map { |task| task.is_a?(Hash) ? task["id"] : nil }
        return "task ids must be unique nonempty Strings" unless ids.all? { |id| id.is_a?(String) && !id.empty? } && ids.uniq.length == ids.length
        tasks.each do |task|
          return "task needs steps and finish_time" unless task["steps"].is_a?(Array) && task["finish_time"].is_a?(Integer)
          previous_time = -1
          task["steps"].each do |step|
            return "unsupported or malformed task step" unless step.is_a?(Hash) && %w[input service checkpoint external_io].include?(step["op"]) && step["time"].is_a?(Integer)
            return "task steps and finish_time must be nonnegative and ordered" unless step["time"] >= previous_time && step["time"] >= 0 && step["time"] <= task["finish_time"]
            previous_time = step["time"]
            return "input fixture missing" if step["op"] == "input" && !inputs.key?(step["key"])
            return "service response fixture missing" if step["op"] == "service" &&
              (!step["service"].is_a?(String) || !step["operation"].is_a?(String) || !responses.key?(step["response_key"]))
          end
        end
        JSON.generate([inputs, responses, tasks])
        nil
      rescue StandardError
        "scenario contains values that cannot be validated"
      end
      private_class_method :validate

      def causal_trace?(trace, tasks)
        positions = trace.each_with_index.to_h { |event, index| [[event.dig("payload", "task"), event.dig("payload", "step"), event.fetch("kind")], index] }
        tasks.all? do |task|
          id = task.fetch("id")
          fork_at = positions.fetch([id, nil, "fork"], nil)
          join_at = positions.fetch([id, nil, "join"], nil)
          step_positions = task.fetch("steps").each_index.map { |index| positions.fetch([id, index, task.fetch("steps")[index].fetch("op")], nil) }
          !fork_at.nil? && !join_at.nil? && step_positions.none?(&:nil?) &&
            ([fork_at] + step_positions + [join_at]) == ([fork_at] + step_positions + [join_at]).sort
        end
      end
      private_class_method :causal_trace?

      def causal_trace?(trace, tasks)
        positions = trace.each_with_index.to_h { |event, index| [[event.dig("payload", "task"), event.dig("payload", "step"), event.fetch("kind")], index] }
        tasks.all? do |task|
          id = task.fetch("id")
          fork_at = positions.fetch([id, nil, "fork"], nil)
          join_at = positions.fetch([id, nil, "join"], nil)
          step_positions = task.fetch("steps").each_index.map { |index| positions.fetch([id, index, task.fetch("steps")[index].fetch("op")], nil) }
          !fork_at.nil? && !join_at.nil? && step_positions.none?(&:nil?) &&
            ([fork_at] + step_positions + [join_at]) == ([fork_at] + step_positions + [join_at]).sort
        end
      end
      private_class_method :causal_trace?

      def digest(value) = Digest::SHA256.hexdigest(JSON.generate(value))
      private_class_method :digest
      def copy(value) = JSON.parse(JSON.generate(value))
      private_class_method :copy
      def rejected(code, message)
        { "schema" => 1, "kind" => "rubyvow_virtual_task_replay", "status" => "REJECTED", "complete" => false,
          "reason_codes" => [code], "message" => message }
      end
      private_class_method :rejected
    end
  end
end
