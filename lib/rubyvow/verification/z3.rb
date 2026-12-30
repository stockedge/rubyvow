# frozen_string_literal: true

require_relative 'process_runner'

module RubyVow
  module Verification
    class Z3
      def initialize(timeout_ms: 3000)
        @timeout_ms = timeout_ms
      end

      def check_unsat(script)
        exe = ENV.fetch('RUBYVOW_Z3', 'z3')
        result = ProcessRunner.run([exe, '-in', '-smt2'], input: "(set-option :timeout #{@timeout_ms})\n#{script}\n(check-sat)\n", timeout_seconds: @timeout_ms / 1000.0 + 1)
        out, err, status = result.values_at(:out, :err, :status)
        return { status: :unknown, detail: 'Z3 process timed out' } if result[:timeout]
        return { status: :unknown, detail: err.empty? ? 'z3 exited unsuccessfully' : err } unless status.success?
        answer = out.lines.map(&:strip).find { |line| %w[sat unsat unknown].include?(line) }
        { status: answer&.to_sym || :unknown, detail: out }
      rescue Errno::ENOENT, Timeout::Error => e
        { status: :unknown, detail: "Z3 unavailable: #{e.message}" }
      end
    end
  end
end
