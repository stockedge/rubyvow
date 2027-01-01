# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require 'json'
require 'stringio'
require_relative '../../lib/rubyvow/core'
require_relative '../../lib/rubyvow/cli'

class RV39SolverDomainConflictTest < Minitest::Test
  def test_false_unsat_for_normal_entry_domain_is_a_quarantine_conflict
    with_fake_unsat do
      method = {
        target: 'RV39.normal', name: 'normal', mode: 'partial', body: 'n + 1', return_type: 'Integer',
        params: [{ name: 'n', type: 'Integer' }],
        clauses: [{ kind: 'requires', text: 'n >= 0' }, { kind: 'ensures', text: 'result > n' }]
      }
      report = RubyVow::Verification::Checker.new(method, 'source-digest', 'rv39.rbv').run
      obligation = report.fetch(:obligations).find { |item| item[:id] == 'RV39.normal:verification' }
      assert_equal 'UNKNOWN', obligation[:status]
      assert_includes obligation[:reason_codes], 'SMT_DOMAIN_CONTRADICTS_WITNESS'
      assert_includes obligation[:reason_codes], 'SOLVER_REPLAY_CONFLICT'
      assert_cli_quarantines(report)
    end
  end

  def test_false_unsat_for_exception_entry_domain_is_a_quarantine_conflict
    with_fake_unsat do
      method = {
        target: 'RV39.exceptional', name: 'exceptional', mode: 'partial', body: 'raise ArgumentError',
        params: [{ name: 'n', type: 'Integer' }],
        clauses: [{ kind: 'requires', text: 'n >= 0' }, { kind: 'fails', text: 'ArgumentError' },
          { kind: 'ensures_on', exception: 'ArgumentError', text: 'n >= 0' }]
      }
      report = RubyVow::Verification::Checker.new(method, 'source-digest', 'rv39.rbv').run
      obligation = report.fetch(:obligations).find { |item| item[:id] == 'RV39.exceptional:exception' }
      assert_equal 'UNKNOWN', obligation[:status]
      assert_includes obligation[:reason_codes], 'EXCEPTION_DOMAIN_REPLAY_CONFLICT'
      assert_includes obligation[:reason_codes], 'SOLVER_REPLAY_CONFLICT'
      assert_cli_quarantines(report)
    end
  end

  private

  def with_fake_unsat
    fake_solver = Object.new
    fake_solver.define_singleton_method(:check_unsat) do |_script|
      { status: :unsat, detail: 'RV39 fault injection: false UNSAT for entry domain' }
    end
    z3 = RubyVow::Verification::Z3.singleton_class
    original_new = z3.instance_method(:new)
    z3.define_method(:new) { |**_options| fake_solver }
    yield
  ensure
    z3.define_method(:new, original_new) if z3 && original_new
  end

  def assert_cli_quarantines(report)
    Dir.mktmpdir('rubyvow-rv39-conflict') do |dir|
      source_path = File.join(dir, 'source.rbv')
      quarantine_path = File.join(dir, 'solver-quarantine.json')
      File.write(source_path, "# rubyvow: 1\n")
      core = RubyVow::Core.singleton_class
      original_check = core.instance_method(:check)
      old_quarantine = ENV['RUBYVOW_QUARANTINE_PATH']
      old_stdout = $stdout
      core.define_method(:check) { |_path, **_options| report }
      ENV['RUBYVOW_QUARANTINE_PATH'] = quarantine_path
      output = StringIO.new
      $stdout = output
      assert_equal 4, RubyVow::CLI.run(['verify', source_path, '--format', 'json'])
      payload = JSON.parse(output.string)
      assert_equal 'ERROR', payload.fetch('status')
      assert_equal 'QUARANTINED', payload.dig('quarantine', 'status')
      assert_equal true, payload.dig('quarantine', 'persisted')
      assert File.file?(quarantine_path)
    ensure
      $stdout = old_stdout if old_stdout
      old_quarantine ? ENV['RUBYVOW_QUARANTINE_PATH'] = old_quarantine : ENV.delete('RUBYVOW_QUARANTINE_PATH')
      core.define_method(:check, original_check) if core && original_check
    end
  end
end
