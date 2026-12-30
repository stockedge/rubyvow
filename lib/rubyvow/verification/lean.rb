# frozen_string_literal: true

require 'tempfile'
require_relative 'process_runner'

module RubyVow
  module Verification
    class Lean
      def check(source, timeout_seconds: 90)
        Tempfile.create(['rubyvow-', '.lean']) do |file|
          file.write(source)
          file.flush
          exe = ENV['RUBYVOW_LEAN'] || File.join(ENV.fetch('USERPROFILE', ''), '.elan', 'toolchains', 'leanprover--lean4---v4.37.1', 'bin', 'lean.exe')
          exe = 'lean' unless File.file?(exe)
          result = ProcessRunner.run([exe, file.path], timeout_seconds: timeout_seconds)
          { valid: result[:status]&.success? && !result[:timeout], output: [result[:out], result[:err], (result[:timeout] ? 'Lean timed out' : nil)].compact.reject(&:empty?).join("\n") }
        end
      rescue Errno::ENOENT, Timeout::Error => e
        { valid: false, output: "Lean unavailable: #{e.message}" }
      end
    end
  end
end
