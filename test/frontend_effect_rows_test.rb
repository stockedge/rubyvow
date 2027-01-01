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
        nondeterministic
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
      assert_includes result.methods.first[:clauses].map { |clause| clause[:kind] }, 'nondeterministic'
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

  def test_nondeterministic_clause_is_boolean_upper_bound_in_dialect_12
    source = <<~'RBV'
      # rubyvow: 1.2
      class Effects
        verified def self.pick() -> Integer
          nondeterministic
          ensures result >= 0
          1
        end
      end
    RBV
    result = RubyVow::Frontend::Source.new('nondeterministic.rbv', source).parse
    assert_empty result.errors, result.errors.inspect
    assert_includes result.methods.first[:clauses], { kind: 'nondeterministic', text: '', line: 4 }
    assert_includes RubyVow::Frontend::Source.new('old.rbv', source.sub('1.2', '1.1')).parse.errors.map { |e| e[:code] }, 'RUBYVOW_DIALECT_REQUIRED'

    ordinary = "# rubyvow: 1.1\nclass Effects\ndef self.call\n  nondeterministic\nend\nend\n"
    assert_empty RubyVow::Frontend::Source.new('ordinary.rbv', ordinary).parse.errors

    comment = "# @vow verified () -> Integer\n# @nondeterministic\n# @ensures result >= 0\ndef self.pick; 1; end\n"
    parsed_comment = RubyVow::Frontend::Source.new('nondet.rb', comment).parse
    assert_empty parsed_comment.errors, parsed_comment.errors.inspect
    assert_equal '', parsed_comment.methods.first[:clauses].find { |c| c[:kind] == 'nondeterministic' }[:text]

    multiline = <<~'RBV'
      # rubyvow: 1.2
      class Effects
        verified def self.pick(
        ) -> Integer
          nondeterministic # upper bound
          ensures result >= 0
          1
        end
      end
    RBV
    old_dialect = RubyVow::Frontend::Source.dialect_feature_error(multiline.sub('1.2', '1.1'), '1.1')
    assert_equal 'RUBYVOW_DIALECT_REQUIRED', old_dialect[:code]
  end

  def test_nondeterministic_rejects_arguments_and_pure_clash
    source = "# rubyvow: 1.2\nclass Effects\nverified def self.pick() -> Integer\nnondeterministic yes\nensures result == 1\n1\nend\nend\n"
    assert_includes RubyVow::Frontend::Source.new('bad.rbv', source).parse.errors.map { |e| e[:code] }, 'INVALID_EFFECT_ROW'
    conflict = source.sub('nondeterministic yes', "nondeterministic\npure")
    assert_includes RubyVow::Frontend::Source.new('pure.rbv', conflict).parse.errors.map { |e| e[:code] }, 'CONTRADICTORY_PURE_EFFECT'

    invalid_header = source.sub('nondeterministic yes', 'nondeterministic true')
    parsed = RubyVow::Frontend::Source.new('invalid.rbv', invalid_header).parse
    assert_includes parsed.errors.map { |e| e[:code] }, 'INVALID_EFFECT_ROW'
    refute_equal 'nondeterministic true', parsed.methods.first&.fetch(:body)
  end

  def test_yield_bounds_are_dialect_12_rows_and_keep_multi_statement_bodies
    source = <<~'RBV'
      # rubyvow: 1.2
      class Blocks
      verified def self.call() -> Integer
          yields at_most_once
          ensures result == 1
          before = 0
          if true
            yield 1
          else
            yield 2
          end
          before + 1
        end
      end
    RBV
    result = RubyVow::Frontend::Source.new('blocks.rbv', source).parse
    assert_empty result.errors, result.errors.inspect
    assert_equal [{ kind: 'yields', text: 'at_most_once', line: 4 }], result.methods.first[:clauses].select { |c| c[:kind] == 'yields' }
    assert_includes result.methods.first[:body], "yield 1"
    assert_includes result.methods.first[:body], "yield 2"
    assert_includes result.methods.first[:body], "before = 0"
    assert_equal 'RUBYVOW_DIALECT_REQUIRED', RubyVow::Frontend::Source.new('old.rbv', source.sub('1.2', '1.1')).parse.errors.first[:code]

    zero_yields = <<~'RBV'
      # rubyvow: 1.2
      class Blocks
        verified def self.zero() -> Integer
          yields once
          ensures result == 1
          first = 1
          second = 2
          return first + second
        end
      end
    RBV
    zero = RubyVow::Frontend::Source.new('zero.rbv', zero_yields).parse
    assert_empty zero.errors, zero.errors.inspect
    assert_equal "first = 1\nsecond = 2\nreturn first + second", zero.methods.first[:body]
    assert zero.methods.first[:unsupported_body]
  end

  def test_yield_bounds_parse_in_comments_and_sidecars_and_reject_bad_or_duplicate
    comment = "# @vow verified () -> Integer\n# @yields once\n# @ensures result == 1\ndef self.run; yield 1; end\n"
    parsed = RubyVow::Frontend::Source.new('yield.rb', comment).parse
    assert_empty parsed.errors, parsed.errors.inspect
    assert_equal 'once', parsed.methods.first[:clauses].find { |c| c[:kind] == 'yields' }[:text]

    Dir.mktmpdir('rubyvow-yields') do |dir|
      impl = File.join(dir, 'yield.rb')
      File.write(impl, "class YieldSidecar; def self.run; yield 1; end; end\n")
      path = File.join(dir, 'yield.rbvs')
      sidecar = "spec YieldSidecar.run\n  verified () -> Integer\n  yields many\n  ensures result == 1\nend\n"
      File.write(path, sidecar)
      side = RubyVow::Frontend::Source.new(path, sidecar, source_path: impl).parse
      assert_empty side.errors, side.errors.inspect
      assert_equal 'many', side.methods.first[:clauses].find { |c| c[:kind] == 'yields' }[:text]
    end

    ['yields', 'yields twice', "yields once\nyields many"].each do |bad_rows|
      bad = "# rubyvow: 1.2\nclass Blocks\nverified def self.run() -> Integer\n#{bad_rows}\nensures result == 1\n1\nend\nend\n"
      assert_includes RubyVow::Frontend::Source.new('bad.rbv', bad).parse.errors.map { |e| e[:code] }, 'INVALID_EFFECT_ROW'
    end
  end

  private

  def rows(method)
    method.fetch(:clauses).select { |clause| %w[needs reads writes fails].include?(clause[:kind]) }
          .map { |clause| [clause[:kind], clause[:text]] }
  end
end
