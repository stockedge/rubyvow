# frozen_string_literal: true

require "json"
require "optparse"
require "digest"
require "fileutils"
require "open3"

module RubyVow
  module Acceptance
    SUITES = (%w[cli core integration language11 ownership sql transactions quint concurrency translation synthesis packages lsp layers linear results tasks history guarantees models proof-closure soundness checker-mutants end-to-end] + (1..54).map { |n| format("t%02d", n) }).freeze

    def self.run(argv)
      suite = nil; all = false; target = "2.0"; output = nil
      OptionParser.new do |o|
        o.on("--suite NAME") { |v| suite = v }
        o.on("--all") { all = true }
        o.on("--target VERSION") { |v| target = v }
        o.on("--output PATH") { |v| output = v }
      end.parse!(argv)
      raise "target must be 2.0" unless target == "2.0"
      names = all ? SUITES : [suite].compact
      raise "select --suite or --all" if names.empty?
      unknown = names - SUITES
      raise "unknown suite(s): #{unknown.join(', ')}" unless unknown.empty?
      results = names.map do |name|
        if supported_suite?(name)
          run_test_suite(name)
        else
          is_test_id = name.match?(/\At\d{2}\z/)
          { name: name, status: "UNSUPPORTED", expected: (is_test_id ? 1 : nil), executed: 0,
            unexecuted_suites: 1, unexecuted_tests: (is_test_id ? 1 : nil), failed: 0, skipped: 1,
            reason: "suite not implemented; cannot claim acceptance" }
        end
      end
      code = if results.any? { |r| r[:failed].to_i.positive? }
               1
             elsif all
               results.all? { |r| r[:status] == "PROVED" } ? 0 : 3
             else
               results.all? { |r| %w[TESTED PROVED].include?(r[:status]) } ? 0 : 3
             end
      aggregate = code == 1 ? "REFUTED" : (results.all? { |r| r[:status] == "PROVED" } ? "PROVED" : (code.zero? ? "TESTED" : "UNKNOWN"))
      report = { schema: 3, run_id: "local-#{Process.pid}-#{Time.now.utc.strftime('%Y%m%dT%H%M%SZ')}", target: target, status: aggregate, complete: results.all? { |r| r[:failed].to_i.zero? && r[:skipped].to_i.zero? }, source_digest: "not-captured", plan_digest: Digest::SHA256.file(File.expand_path("../../work/plan.json", __dir__)).hexdigest, suites: results,
        totals: {
          suites_expected: results.length,
          suites_executed: results.count { |r| r[:skipped].to_i.zero? },
          suites_unexecuted: results.count { |r| r[:skipped].to_i.positive? },
          suites_failed: results.count { |r| r[:status] == "REFUTED" },
          tests_expected_known: results.sum { |r| r[:expected].to_i },
          tests_executed: results.sum { |r| r[:executed].to_i },
          tests_unexecuted_known: results.sum { |r| r[:unexecuted_tests].to_i },
          tests_failed: results.sum { |r| r[:failed].to_i },
          unknown_test_count_suites: results.count { |r| r[:status] == "UNSUPPORTED" && r[:expected].nil? }
        } }
      if output
        FileUtils.mkdir_p(File.dirname(File.expand_path(output)))
        File.write(output, JSON.pretty_generate(report) + "\n")
      end
      puts(JSON.generate(report))
      code
    rescue StandardError => e
      puts(JSON.generate({ schema: 3, status: "ERROR", complete: false, errors: [{ code: "ACCEPTANCE_ARGUMENT", message: e.message }] }))
      2
    end

    def self.run_test_suite(name)
      tests = case name
              when "cli" then ["test/cli_boundary_test.rb"]
              when "core" then ["test/core_test.rb"]
              when "integration"
                Dir[File.expand_path("../../test/integration/*_test.rb", __dir__)].sort.map { |path| path.delete_prefix(File.expand_path("../..", __dir__) + File::SEPARATOR) }
              else
                ["test/conformance/#{name.upcase}_test.rb"]
              end
      outputs = tests.map do |rel|
        z3 = Dir[File.expand_path("../../../../work/z3_solver/*/data/bin/z3.exe", __dir__)].first
        env = z3 ? { "RUBYVOW_Z3" => z3 } : {}
        Open3.capture3(env, RbConfig.ruby, "-I", File.expand_path("../../lib", __dir__), File.expand_path("../../#{rel}", __dir__))
      end
      stdout = outputs.map(&:first).join("\n")
      stderr = outputs.map(&:last).join("\n")
      status = outputs.map(&:last).find { |s| !s.success? } || outputs.last.last
      code = status.success? ? 0 : 1
      run_counts = stdout.scan(/([0-9]+) runs?, ([0-9]+) assertions?, ([0-9]+) failures?, ([0-9]+) errors?, ([0-9]+) skips?/)
      runs = run_counts.sum { |row| row[0].to_i }
      assertions = run_counts.sum { |row| row[1].to_i }
      failures = run_counts.sum { |row| row[2].to_i + row[3].to_i }
      manifest_digest = Digest::SHA256.hexdigest(tests.map { |rel| "#{rel}:#{Digest::SHA256.file(File.expand_path("../../#{rel}", __dir__)).hexdigest}" }.join("\n"))
      { name: name, status: code.zero? && runs.positive? && failures.zero? ? "TESTED" : "REFUTED", expected: runs, executed: runs,
        unexecuted_suites: 0, unexecuted_tests: 0, assertions: assertions, failed: failures,
        skipped: run_counts.sum { |row| row[4].to_i }, output: stdout, error: stderr,
        evidence_digest: Digest::SHA256.hexdigest(stdout + stderr), test_manifest_digest: manifest_digest,
        command: tests.map { |t| "ruby -I lib #{t}" }.join(" && "), exit_code: code }
    end

    def self.supported_suite?(name)
      return true if %w[cli core integration].include?(name)
      name.match?(/\At\d{2}\z/) && File.file?(File.expand_path("../../test/conformance/#{name.upcase}_test.rb", __dir__))
    end
  end
end
