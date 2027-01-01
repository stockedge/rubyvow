# frozen_string_literal: true

require 'minitest/autorun'
require 'rubyvow/core'
require_relative '../../lib/rubyvow/verification/k_correspondence'
require_relative '../../lib/rubyvow/verification/lean'

class TrustedLeanTimeoutTest < Minitest::Test
  def test_k_correspondence_uses_environment_only_when_no_explicit_timeout_exists
    original = ENV['RUBYVOW_LEAN_TIMEOUT_SECONDS']
    ENV['RUBYVOW_LEAN_TIMEOUT_SECONDS'] = '480'
    checker = RubyVow::Verification::KCorrespondence.new

    assert_equal [480, 'environment'], checker.send(:resolve_lean_timeout, nil)
    assert_equal [12, 'explicit'], checker.send(:resolve_lean_timeout, 12)
  ensure
    original.nil? ? ENV.delete('RUBYVOW_LEAN_TIMEOUT_SECONDS') : ENV['RUBYVOW_LEAN_TIMEOUT_SECONDS'] = original
  end

  def test_invalid_environment_timeout_fails_closed_in_both_entry_points
    original = ENV['RUBYVOW_LEAN_TIMEOUT_SECONDS']
    ENV['RUBYVOW_LEAN_TIMEOUT_SECONDS'] = 'bad'
    checker = RubyVow::Verification::KCorrespondence.new

    assert_raises(ArgumentError) { checker.send(:resolve_lean_timeout, nil) }
    assert_raises(ArgumentError) { RubyVow::Verification::PrismBridge.trusted_lean_timeout(nil) }
  ensure
    original.nil? ? ENV.delete('RUBYVOW_LEAN_TIMEOUT_SECONDS') : ENV['RUBYVOW_LEAN_TIMEOUT_SECONDS'] = original
  end

  def test_lean_memory_exhaustion_is_unavailable
    runner = RubyVow::Verification::ProcessRunner
    original_run = runner.method(:run)
    runner.define_singleton_method(:run) do |*_args, **_kwargs|
      status = Struct.new(:success) { def success? = success }.new(false)
      { out: '', err: 'out of memory', status: status, timeout: false }
    end
    result = RubyVow::Verification::Lean.new.check("theorem tiny : True := by trivial\n")

    refute result.fetch(:valid)
    assert_equal 'unavailable', result.fetch(:failure_kind)
  ensure
    runner.define_singleton_method(:run, original_run) if runner && original_run
  end
end
