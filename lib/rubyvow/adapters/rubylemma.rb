# frozen_string_literal: true

require "json"
require "open3"
require "rbconfig"
require "timeout"

module RubyVow
  module Adapters
    # Versioned, read-only bridge to the RubyLemma CLI. Application code is
    # never interpolated into a shell command; only explicitly selected files
    # are passed as argv to the upstream process.
    class RubyLemma
      PROTOCOL_VERSION = 1
      DEFAULT_TIMEOUT = 30
      REQUIRED_REPORT_FIELDS = %w[converged].freeze

      Result = Struct.new(:status, :report, :stdout, :stderr, :exitstatus,
                          :upstream_revision, keyword_init: true) do
        def converged? = status == :converged
      end

      def initialize(root:, revision:, ruby: RbConfig.ruby, timeout: DEFAULT_TIMEOUT)
        @root = File.realpath(root)
        @revision = revision.to_s
        @ruby = ruby
        @timeout = Float(timeout)
        raise ArgumentError, "timeout must be positive" unless @timeout.positive?

        actual = git("rev-parse", "HEAD").strip
        raise ArgumentError, "RubyLemma revision mismatch: expected #{@revision}, got #{actual}" unless actual == @revision
      end

      # Calls the real version-space CEGIS command. `spec`, `impl_file`, class,
      # and method are explicit trusted fixture inputs, never inferred.
      def version_space(spec:, impl_file:, klass:, method:, max_rounds: 8)
        spec_path = File.realpath(spec)
        implementation_path = File.realpath(impl_file)
        ensure_within_upstream!(spec_path)
        ensure_within_upstream!(implementation_path)
        argv = [@ruby, File.join(@root, "tools", "version_space_cegis.rb"),
                "--allow-execution", "--spec", spec_path,
                "--impl-file", implementation_path, "--class", klass.to_s,
                "--method", method.to_s, "--max-rounds", Integer(max_rounds).to_s]
        stdout, stderr, status = timed_capture(argv)
        report = parse_report(stdout)
        state = case status.exitstatus
                when 0 then report.fetch("converged") ? :converged : :protocol_error
                when 1
                  if report.fetch("converged")
                    :protocol_error
                  elsif report.fetch("status", "").to_s.match?(/unknown|unavailable|error|unsupported|inconclusive|timeout/i)
                    :unknown
                  else
                    :not_converged
                  end
                when 2 then :input_error
                else :upstream_error
                end
        Result.new(status: state, report: report, stdout: stdout, stderr: stderr,
                   exitstatus: status.exitstatus, upstream_revision: @revision)
      rescue Timeout::Error
        Result.new(status: :timeout, report: nil, stdout: "", stderr: "timed out",
                   exitstatus: nil, upstream_revision: @revision)
      rescue JSON::ParserError, KeyError => error
        Result.new(status: :protocol_error, report: nil, stdout: "",
                   stderr: "#{error.class}: #{error.message}", exitstatus: nil,
                   upstream_revision: @revision)
      end

      private

      def timed_capture(argv)
        stdin, stdout, stderr, waiter = Open3.popen3(
          { "RUBYOPT" => nil, "BUNDLE_GEMFILE" => nil }, *argv, chdir: @root
        )
        stdin.close
        out_reader = Thread.new { stdout.read }
        err_reader = Thread.new { stderr.read }
        begin
          status = Timeout.timeout(@timeout) { waiter.value }
          [out_reader.value, err_reader.value, status]
        rescue Timeout::Error
          Process.kill("KILL", waiter.pid) if waiter.alive?
          waiter.value
          raise
        ensure
          [stdout, stderr].each { |io| io.close unless io.closed? }
          out_reader.kill if out_reader.alive?
          err_reader.kill if err_reader.alive?
        end
      end

      def parse_report(stdout)
        report = JSON.parse(stdout)
        raise JSON::ParserError, "report must be an object" unless report.is_a?(Hash)
        missing = REQUIRED_REPORT_FIELDS - report.keys
        raise KeyError, "missing report fields: #{missing.join(', ')}" unless missing.empty?
        raise JSON::ParserError, "converged must be boolean" unless [true, false].include?(report["converged"])
        report
      end

      def git(*args)
        stdout, stderr, status = Open3.capture3("git", *args, chdir: @root)
        raise ArgumentError, "cannot inspect RubyLemma checkout: #{stderr}" unless status.success?
        stdout
      end

      def ensure_within_upstream!(path)
        prefix = @root + File::SEPARATOR
        raise ArgumentError, "RubyLemma fixture is outside pinned checkout" unless path.start_with?(prefix)
      end
    end
  end
end
