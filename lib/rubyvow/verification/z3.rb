# frozen_string_literal: true

require_relative 'process_runner'
require_relative 'quarantine'

module RubyVow
  module Verification
    class Z3
      def initialize(timeout_ms: 3000)
        @timeout_ms = timeout_ms
      end

      def check_unsat(script)
        return { status: :unknown, detail: 'Z3 executable is quarantined after a solver/replay conflict' } if Quarantine.quarantined?
        exe = ENV.fetch('RUBYVOW_Z3', 'z3')
        result = ProcessRunner.run([exe, '-in', '-smt2'], input: "(set-option :timeout #{@timeout_ms})\n#{script}\n(check-sat)\n", timeout_seconds: @timeout_ms / 1000.0 + 1)
        out, err, status = result.values_at(:out, :err, :status)
        return { status: :unknown, detail: 'Z3 process timed out' } if result[:timeout]
        return { status: :unknown, detail: err.empty? ? 'z3 exited unsuccessfully' : err } unless status.success?
        responses = out.lines.map(&:strip).reject(&:empty?)
        unless responses.length == 1 && %w[sat unsat unknown].include?(responses.first)
          return { status: :unknown, detail: "malformed Z3 stdout: expected exactly one status line, got #{out.inspect}" }
        end
        { status: responses.first.to_sym, detail: out }
      rescue Errno::ENOENT, Timeout::Error => e
        { status: :unknown, detail: "Z3 unavailable: #{e.message}" }
      end
    end
  end
end
