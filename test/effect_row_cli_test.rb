# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require 'stringio'
require 'json'
require_relative '../lib/rubyvow/cli'
require_relative '../lib/rubyvow/core'

class RubyVowEffectRowCliTest < Minitest::Test
  def with_source(source, extension: '.rbv')
    Dir.mktmpdir('rubyvow-effect-row-cli') do |root|
      path = File.join(root, "input#{extension}")
      File.write(path, source)
      yield path
    end
  end

  def test_invalid_effect_rows_and_pure_contradictions_are_cli_input_errors
    rows = ['needs', 'reads none, users', 'writes users,', 'fails RecordMissing,']
    sources = rows.map do |row|
      "# rubyvow: 1.1\nclass BadRows\n  verified def self.call() -> Integer\n    #{row}\n    ensures result == 1\n    1\n  end\nend\n"
    end
    sources << <<~'RBV'
      # rubyvow: 1.1
      class ContradictoryRows
        verified def self.call() -> Integer
          pure
          reads users
          ensures result == 1
          1
        end
      end
    RBV

    sources.each do |source|
      with_source(source) do |path|
        prior_stdout = $stdout
        capture = StringIO.new
        $stdout = capture
        exit_code = RubyVow::CLI.run(['check', path, '--format', 'json'])
        $stdout = prior_stdout
        report = JSON.parse(capture.string)
        assert_equal 2, exit_code, report.inspect
        assert_equal 'ERROR', report.fetch('status'), report.inspect
        assert_includes %w[INVALID_EFFECT_ROW CONTRADICTORY_PURE_EFFECT], report.dig('errors', 0, 'code')
      ensure
        $stdout = prior_stdout if prior_stdout
      end
    end
  end

  def test_unknown_call_does_not_prove_a_declared_effect_row
    source = <<~'RBV'
      # rubyvow: 1.1
      class UnknownEffectCall
        verified def self.call() -> Integer
          reads wall_time
          ensures result == 7
          unknown_service()
        end
      end
    RBV
    with_source(source) do |path|
      report = RubyVow::Core.check(path)
      refute_equal 'PROVED', report.fetch(:status), report.inspect
      refute report.fetch(:obligations).any? { |obligation| obligation[:status] == 'PROVED' }, report.inspect
    end
  end

  def test_malformed_comment_contract_rows_are_cli_input_errors
    with_source(<<~'RB', extension: '.rb') do |path|
      class CommentRows
        # @vow verified () -> Integer
        # @reads cache,,clock
        # @ensures result == 1
        def self.call
          1
        end
      end
    RB
      assert_cli_input_error(path, 'INVALID_EFFECT_ROW')
    end
  end

  def test_malformed_sidecar_rows_are_cli_input_errors_with_implementation_present
    Dir.mktmpdir('rubyvow-effect-row-sidecar-cli') do |root|
      implementation = File.join(root, 'sidecar.rb')
      sidecar = File.join(root, 'sidecar.rbvs')
      File.write(implementation, "class SidecarRows; def self.call; 1; end; end\n")
      File.write(sidecar, <<~'RBVS')
        spec SidecarRows.call
          verified () -> Integer
          writes none, cache
          ensures result == 1
        end
      RBVS

      assert_cli_input_error(sidecar, 'INVALID_EFFECT_ROW')
    end
  end

  def test_none_and_valid_effect_names_are_not_malformed
    source = <<~'RBV'
      # rubyvow: 1.1
      class ValidRows
        verified def self.call() -> Integer
          needs none
          reads Cache::Clock, local_resource
          writes none
          fails none
          ensures result == 1
          1
        end
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('valid-rows.rbv', source).parse
    refute_includes parsed.errors.map { |error| error[:code] }, 'INVALID_EFFECT_ROW'
    assert_empty parsed.errors, parsed.errors.inspect
  end

  private

  def assert_cli_input_error(path, expected_code)
    prior_stdout = $stdout
    capture = StringIO.new
    $stdout = capture
    exit_code = RubyVow::CLI.run(['check', path, '--format', 'json'])
    $stdout = prior_stdout
    report = JSON.parse(capture.string)
    assert_equal 2, exit_code, report.inspect
    assert_equal 'ERROR', report.fetch('status'), report.inspect
    assert_includes report.fetch('errors').map { |error| error['code'] }, expected_code
  ensure
    $stdout = prior_stdout if prior_stdout
  end
end
