# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/analysis/yield_counts'
require_relative '../../lib/rubyvow/core'

YIELD_RUNTIME_SOURCE = <<~'RUBY'
  class YieldRuntimeFixtures
    def self.branch(flag)
      if flag then yield :yes else yield :no end
      :done
    end
    def self.correlated(flag)
      yield :first if flag
      yield :second unless flag
      :done
    end
    def self.early_return(flag)
      return :early unless flag
      yield :late
      :done
    end
    def self.ensure_yields(flag)
      begin
        yield :body if flag
      ensure
        yield :cleanup
      end
      :done
    end
    def self.zero_yields(_flag); :done; end
    def self.abrupt; yield :before_exit; :unreachable; end
  end
RUBY

class YieldRuntimeFixtures
  def self.branch(flag)
    if flag then yield :yes else yield :no end
    :done
  end
  def self.correlated(flag)
    yield :first if flag
    yield :second unless flag
    :done
  end
  def self.early_return(flag)
    return :early unless flag
    yield :late
    :done
  end
  def self.ensure_yields(flag)
    begin
      yield :body if flag
    ensure
      yield :cleanup
    end
    :done
  end
  def self.zero_yields(_flag); :done; end
  def self.abrupt; yield :before_exit; :unreachable; end
end

class YieldRuntimeComparisonTest < Minitest::Test
  def analyze(name, bound: 'many')
    RubyVow::Analysis::YieldCounts.analyze(YIELD_RUNTIME_SOURCE,
      target: "YieldRuntimeFixtures.#{name}", bound: bound)
  end

  def observe
    args = []
    capture = proc { |*values| args << values }
    result = yield(capture)
    [args.length, args, result]
  end

  def test_branching_guards_early_return_ensure_and_yield_arguments
    { 'branch' => [true, false], 'correlated' => [true, false] }.each do |name, flags|
      report = analyze(name)
      assert_equal 'TESTED', report['status']
      flags.each do |flag|
        count, args, = observe { |capture| YieldRuntimeFixtures.public_send(name, flag, &capture) }
        assert_includes report['normal_counts'], count
        expected = if name == 'branch'
                     [flag ? [:yes] : [:no]]
                   else
                     [flag ? [:first] : [:second]]
                   end
        assert_equal expected, args
      end
    end

    early = analyze('early_return', bound: 'at_most_once')
    assert_equal 'TESTED', early['status']
    assert_equal [0, 1], early['normal_counts']
    assert_includes early['exit_traces'].map { |trace| trace['kind'] }, 'return'
    [true, false].each do |flag|
      count, args, result = observe { |capture| YieldRuntimeFixtures.early_return(flag, &capture) }
      assert_includes early['normal_counts'], count
      assert_equal(flag ? [[:late]] : [], args)
      assert_equal(flag ? :done : :early, result)
    end

    ensured = analyze('ensure_yields')
    assert_equal 'TESTED', ensured['status']
    assert_equal [1, 2], ensured['normal_counts']
    [true, false].each do |flag|
      count, args, = observe { |capture| YieldRuntimeFixtures.ensure_yields(flag, &capture) }
      assert_includes ensured['normal_counts'], count
      assert_equal(flag ? [[:body], [:cleanup]] : [[:cleanup]], args)
    end

    zero = analyze('zero_yields', bound: 'once')
    assert_equal 'REFUTED', zero['status']
    assert_equal [0], zero['normal_counts']
    assert_equal [0, [], :done], observe { |capture| YieldRuntimeFixtures.zero_yields(false, &capture) }
  end

  def test_block_exception_and_nonlocal_exit_match_static_exit_kinds
    report = analyze('abrupt')
    kinds = report['exit_traces'].map { |trace| trace['kind'] }
    assert_includes kinds, 'block_exception'
    assert_includes kinds, 'nonlocal_exit'
    seen = []
    assert_raises(RuntimeError) do
      YieldRuntimeFixtures.abrupt { |value| seen << value; raise 'from block' }
    end
    assert_equal [:before_exit], seen
    seen.clear
    assert_equal :stopped, catch(:yield_stop) {
      YieldRuntimeFixtures.abrupt { |value| seen << value; throw :yield_stop, :stopped }
    }
    assert_equal [:before_exit], seen
  end

  def test_duplicate_or_missing_static_targets_remain_unknown
    duplicate = <<~'RUBY'
      class Ambiguous
        def self.call; yield :first; end
      end
      class Ambiguous
        def self.call; yield :second; end
      end
    RUBY
    duplicate_report = RubyVow::Analysis::YieldCounts.analyze(duplicate,
      target: 'Ambiguous.call', bound: 'once')
    assert_equal 'UNKNOWN', duplicate_report['status']
    assert_equal ['YIELD_TARGET_AMBIGUOUS'], duplicate_report['reasons']

    missing_report = RubyVow::Analysis::YieldCounts.analyze(duplicate,
      target: 'Ambiguous.missing', bound: 'once')
    assert_equal 'UNKNOWN', missing_report['status']
    assert_equal ['YIELD_TARGET_MISSING'], missing_report['reasons']
  end

  def test_core_keeps_incorrect_once_declaration_out_of_successful_verification
    rbv_source = <<~'RBV'
      # rubyvow: 1.2
      class ZeroYield
        verified def self.run() -> Integer
          yields once
          ensures result == 1
          0
          1
        end
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('zero.rbv', rbv_source).parse
    assert_empty parsed.errors, parsed.errors.inspect

    # The source given to YieldCounts is the matching trusted Ruby method,
    # since the analysis expects Prism-valid Ruby rather than RubyVow clauses.
    ruby_source = "class ZeroYield\n  def self.run\n    0\n    1\n  end\nend\n"
    report = RubyVow::Verification::Checker.new(parsed.methods.first, 'fixture-digest', 'zero.rbv', source: ruby_source).run
    obligations = report[:obligations]
    scalar = obligations.find { |row| row[:id] == 'ZeroYield.run:verification' }
    yield_row = obligations.find { |row| row[:id] == 'ZeroYield.run:yields' }
    refute_nil scalar
    refute_nil yield_row
    refute_equal 'VERIFIED', scalar[:status]
    assert_equal 'REFUTED', yield_row[:status]
    assert_equal [0], yield_row.dig(:evidence, 'normal_counts')
    assert_equal false, yield_row.dig(:evidence, 'complete')
  end

  def test_core_check_reports_zero_yield_once_violation_end_to_end
    Dir.mktmpdir('rubyvow-yield-core-gate') do |dir|
      path = File.join(dir, 'zero.rbv')
      File.write(path, <<~'RBV')
        # rubyvow: 1.2
        class ZeroYield
          verified def self.run() -> Integer
            yields once
            ensures result == 1
            first = 0
            second = 1
            second
          end
        end
      RBV
      report = RubyVow::Core.check(path)
      refute_equal 'VERIFIED', report[:status] || report['status']
      rows = Array(report[:obligations] || report['obligations'])
      yield_row = rows.find { |row| (row[:id] || row['id']) == 'ZeroYield.run:yields' }
      refute_nil yield_row
      assert_equal 'REFUTED', yield_row[:status] || yield_row['status']
      evidence = yield_row[:evidence] || yield_row['evidence']
      assert_equal [0], evidence[:normal_counts] || evidence['normal_counts']
      assert_equal false, evidence[:complete] || evidence['complete']
    end
  end
end
