# frozen_string_literal: true

require "json"
require "digest"
require "fileutils"
require "securerandom"
require "time"
require_relative "recovery"

module RubyVow
  module Verification
    module Quarantine
      module_function

      def path
        File.expand_path(ENV["RUBYVOW_QUARANTINE_PATH"] || File.join(__dir__, "..", "..", "..", ".rubyvow", "solver-quarantine.json"))
      end

      def fingerprint
        command = ENV.fetch("RUBYVOW_Z3", "z3")
        { "command" => command, "sha256" => File.file?(command) ? Digest::SHA256.file(command).hexdigest : nil }
      end

      def quarantined?
        return false unless File.file?(path)
        document = JSON.parse(File.read(path))
        return true unless document.is_a?(Hash) && document["schema"] == 1 && document["solvers"].is_a?(Array)
        return true unless document["solvers"].all? { |entry| valid_entry?(entry) }
        document["solvers"].any? { |entry| entry["fingerprint"] == fingerprint }
      rescue JSON::ParserError, SystemCallError
        true
      end

      # Calculate what a quarantined checker result invalidates without
      # modifying the persisted solver quarantine registry. Unknown impact is
      # conservative and may invalidate every obligation when checker identity
      # metadata is incomplete.
      def plan_recovery(obligations:, roots:, checker_digest:, impact_known:)
        Recovery.invalidation_set(obligations: obligations, roots: roots,
          checker_digest: checker_digest, impact_known: impact_known)
      end

      def record(reason_code:, details: {})
        destination = path
        directory = File.dirname(destination)
        FileUtils.mkdir_p(directory)
        lock_path = destination + ".lock"
        lock = File.open(lock_path, File::WRONLY | File::CREAT | File::EXCL, 0o600)
        begin
          document = if File.file?(destination)
                       parsed = JSON.parse(File.read(destination))
                       raise "quarantine registry is malformed" unless parsed.is_a?(Hash) && parsed["schema"] == 1 && parsed["solvers"].is_a?(Array)
                       parsed
                     else
                       { "schema" => 1, "solvers" => [] }
                     end
          solver = document["solvers"].find { |entry| entry["fingerprint"] == fingerprint }
          if solver
            solver["incidents"] << { "reason_code" => reason_code.to_s, "details" => details, "recorded_at" => Time.now.utc.iso8601 }
          else
            document["solvers"] << { "fingerprint" => fingerprint,
              "incidents" => [{ "reason_code" => reason_code.to_s, "details" => details, "recorded_at" => Time.now.utc.iso8601 }] }
          end
          temporary = File.join(directory, ".#{File.basename(destination)}.tmp-#{Process.pid}-#{SecureRandom.hex(8)}")
          begin
            File.open(temporary, "wb") do |file|
              file.write(JSON.pretty_generate(document) + "\n")
              file.flush
              file.fsync
            end
            File.rename(temporary, destination)
          ensure
            File.delete(temporary) if File.file?(temporary)
          end
          true
        ensure
          lock.close
          File.delete(lock_path) if File.file?(lock_path)
        end
      rescue StandardError
        false
      end

      def valid_entry?(entry)
        return false unless entry.is_a?(Hash)
        fingerprint = entry["fingerprint"]
        return false unless fingerprint.is_a?(Hash) && fingerprint["command"].is_a?(String)
        return false unless fingerprint["sha256"].nil? || fingerprint["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
        incidents = entry["incidents"]
        incidents.is_a?(Array) && incidents.all? do |incident|
          incident.is_a?(Hash) && incident["reason_code"].is_a?(String) && incident["recorded_at"].is_a?(String)
        end
      end
      private_class_method :valid_entry?
    end
  end
end
