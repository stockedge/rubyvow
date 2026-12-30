# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'

class T06VacuityRejectionTest < Minitest::Test
  def setup
    z3 = ENV['RUBYVOW_Z3'] || File.expand_path('../../../../work/z3_solver/z3_solver-5.3.3.0.data/data/bin/z3.exe', __dir__)
    flunk 'T06 requires a real Z3 executable; set RUBYVOW_Z3' unless File.file?(z3)
    ENV['RUBYVOW_Z3'] = z3
  end

  def check(source)
    Dir.mktmpdir('rubyvow-t06') do |dir|
      path = File.join(dir, 'vacuous.rbv')
      File.write(path, source)
      return RubyVow::Core.check(path)
    end
  end

  def test_inconsistent_requires_is_reported_as_input_contradiction
    source = <<~RBV
      # rubyvow: 1
      class T06Contradictory
        verified def self.identity(x: Integer) -> Integer
          requires x > 0
          requires x < 0
          ensures result == x
          x
        end
      end
    RBV
    report = check(source)
    assert_equal 'ERROR', report[:status]
    assert_includes report[:reason_codes], 'CONTRADICTORY_PRECONDITION'
    refute report[:obligations].any? { |o| %w[PROVED SMT_VALID].include?(o[:status]) }
  end

  def test_all_raise_body_cannot_prove_normal_ensures
    source = <<~RBV
      # rubyvow: 1
      class T06Raises
        verified def self.never(x: Integer) -> Integer
          requires x >= 0
          ensures result >= 0
          raise RuntimeError
        end
      end
    RBV
    report = check(source)
    assert_equal 'ERROR', report[:status]
    assert_includes report[:reason_codes], 'NO_NORMAL_EXIT'
    assert_equal 'UNKNOWN', report[:obligations].first[:status]
  end
end
