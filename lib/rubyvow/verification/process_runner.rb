# frozen_string_literal: true

require 'open3'

module RubyVow
  module Verification
    module ProcessRunner
      module_function

      def run(argv, input: nil, timeout_seconds: 10, env: nil)
        spawn_args = env ? [env, *argv] : argv
        Open3.popen3(*spawn_args) do |stdin, stdout, stderr, wait_thread|
          out_reader = Thread.new { stdout.read }
          err_reader = Thread.new { stderr.read }
          if input
            stdin.write(input)
          end
          stdin.close
          unless wait_thread.join(timeout_seconds)
            Process.kill('KILL', wait_thread.pid) rescue nil
            wait_thread.join
            out_reader.join(1)
            err_reader.join(1)
            return { out: safe_value(out_reader), err: safe_value(err_reader), status: nil, timeout: true }
          end
          { out: safe_value(out_reader), err: safe_value(err_reader), status: wait_thread.value, timeout: false }
        end
      end

      def safe_value(thread)
        thread.value
      rescue IOError, StandardError
        ''
      end
    end
  end
end
