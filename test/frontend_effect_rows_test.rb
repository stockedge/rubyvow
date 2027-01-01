# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require 'rubyvow/core'

class FrontendEffectRowsTest < Minitest::Test
  def test_rbv_rows_are_normalized_and_none_is_explicit
    source = <<~'RBV'
      # rubyvow: 1
      class Effects
        verified def self.run() -> Integer
          needs Cache
          reads cache, clock
          writes counter
          fails Missing, Timeout
          ensures result == 1
          1
        end
        verified def self.empty() -> Integer
          needs none
          reads none
          writes none
          fails none
          no_raise
          ensures result == 1
          1
        end
      end
    RBV
    result = RubyVow::Frontend::Source.new('effect-rows.rbv', source).parse
    assert_empty result.errors, result.errors.inspect
    assert_equal [%w[needs Cache], %w[reads cache,clock], %w[writes counter], %w[fails Missing,Timeout]], rows(result.methods[0])
    assert_equal %w[none none none none], rows(result.methods[1]).map(&:last)
  end

  def test_real_rb_comment_contract_rows
    Dir.mktmpdir('rubyvow-rows') do |dir|
      path = File.join(dir, 'policy.rb')
      source = <<~'RB'
        # @vow verified () -> Integer
        # @needs Cache
        # @reads cache, clock
        # @writes counter
        # @fails Missing, Timeout
        # @ensures result == 1
        def self.run
          1
        end
      RB
      File.write(path, source)
      result = RubyVow::Frontend::Source.new(path, source).parse
      assert_empty result.errors, result.errors.inspect
      assert_equal [%w[needs Cache], %w[reads cache,clock], %w[writes counter], %w[fails Missing,Timeout]], rows(result.methods.first)
    end
  end

  def test_real_rbvs_rows
    Dir.mktmpdir('rubyvow-sidecar-rows') do |dir|
      implementation = File.join(dir, 'policy.rb')
      File.write(implementation, "class EffectRows; def self.run; 1; end; end\n")
      path = File.join(dir, 'policy.rbvs')
      source = <<~'RBVS'
        spec EffectRows.run
          verified () -> Integer
          needs Cache
          reads cache, clock
          writes counter
          fails Missing, Timeout
          ensures result == 1
        end
      RBVS
      File.write(path, source)
      result = RubyVow::Frontend::Source.new(path, source, source_path: implementation).parse
      assert_empty result.errors, result.errors.inspect
      assert_equal [%w[needs Cache], %w[reads cache,clock], %w[writes counter], %w[fails Missing,Timeout]], rows(result.methods.first)
    end
  end

  def test_rejects_malformed_and_pure_conflict
    base = "# rubyvow: 1\nclass Effects\nverified def self.run() -> Integer\n%s\nensures result == 1\n1\nend\nend\n"
    ['reads cache,,clock', 'writes none, counter', 'needs bad-name', 'fails'].each do |row|
      result = RubyVow::Frontend::Source.new('bad.rbv', base % row).parse
      assert_includes result.errors.map { |e| e[:code] }, 'INVALID_EFFECT_ROW', row
    end
    result = RubyVow::Frontend::Source.new('pure.rbv', base % "needs Cache\npure").parse
    assert_includes result.errors.map { |e| e[:code] }, 'CONTRADICTORY_PURE_EFFECT'
  end

  def test_keyword_shaped_ruby_operations_in_the_body_are_not_effect_rows
    source = <<~'RBV'
      # rubyvow: 1
      class EffectOperations
        verified def self.assignment() -> Integer
          ensures result == 1
          reads   = 1
        end
        verified def self.or_assignment() -> Integer
          ensures result == 1
          writes ||= []
        end
        verified def self.call() -> Integer
          ensures result == 1
          reads(:x)
        end
        verified def self.receiver_call() -> Integer
          ensures result == 1
          obj.reads
        end
        verified def self.command_call() -> Integer
          ensures result == 1
          1
          fails Whatever
        end
      end
    RBV
    result = RubyVow::Frontend::Source.new('effect-operations.rbv', source).parse
    assert_equal ['UNSUPPORTED_BODY'], result.errors.map { |error| error[:code] }
    assert_equal ['reads   = 1', 'writes ||= []', 'reads(:x)', 'obj.reads', "1\nfails Whatever"],
                 result.methods.map { |method| method.fetch(:body) }
    assert result.methods.all? { |method| method.fetch(:clauses).none? { |clause| %w[needs reads writes fails].include?(clause[:kind]) } }
  end

  private

  def rows(method)
    method.fetch(:clauses).select { |clause| %w[needs reads writes fails].include?(clause[:kind]) }
          .map { |clause| [clause[:kind], clause[:text]] }
  end
end
