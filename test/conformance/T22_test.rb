# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'

class T22NominalNullableRefinementTest < Minitest::Test
  def setup
    flunk 'T22 requires a real Z3 executable; set RUBYVOW_Z3' unless ENV['RUBYVOW_Z3'] && File.file?(ENV['RUBYVOW_Z3'])
  end

  def test_distinct_nominal_ids_cannot_be_substituted
    report = check(<<~RBV)
      # rubyvow: 1
      newtype TenantId = Positive
      newtype UserId = Positive
      type Positive = Integer where self > 0
      class T22Ids
        verified def self.convert(tenant: TenantId) -> UserId
          ensures result == tenant
          tenant
        end
      end
    RBV
    assert_equal 'ERROR', report[:status]
    assert_includes report[:reason_codes], 'TYPE_MISMATCH'

    raw_to_nominal = check(<<~RBV)
      # rubyvow: 1
      type Positive = Integer where self > 0
      newtype TenantId = Positive
      class T22Ids
        verified def self.wrap(raw: Integer) -> TenantId
          ensures result == raw
          raw
        end
      end
    RBV
    assert_equal 'ERROR', raw_to_nominal[:status]
    assert_includes raw_to_nominal[:reason_codes], 'TYPE_MISMATCH'

    nominal_to_raw = check(<<~RBV)
      # rubyvow: 1
      type Positive = Integer where self > 0
      newtype TenantId = Positive
      class T22Ids
        verified def self.unwrap(id: TenantId) -> Integer
          ensures result == id
          id
        end
      end
    RBV
    assert_equal 'ERROR', nominal_to_raw[:status]
    assert_includes nominal_to_raw[:reason_codes], 'TYPE_MISMATCH'
  end

  def test_unchecked_nullable_value_is_rejected_but_nil_guard_narrows
    report = check(<<~RBV)
      # rubyvow: 1
      class T22Nullable
        verified def self.identity(value: Integer?) -> Integer
          ensures result == value
          value
        end
      end
    RBV
    assert_equal 'ERROR', report[:status]
    assert_includes report[:reason_codes], 'NULLABLE_NOT_NARROWED'

    assert_equal 'Integer', RubyVow::Analysis::Types.narrow_nullable('Integer?', variable: 'value', predicate: 'value.nil?', branch: :else)
    assert_equal 'nil', RubyVow::Analysis::Types.narrow_nullable('Integer?', variable: 'value', predicate: 'value.nil?', branch: :then)
    assert_equal 'Integer', RubyVow::Analysis::Types.narrow_nullable('Integer?', variable: 'value', predicate: '!value.nil?', branch: :then)
    assert_equal 'Integer?', RubyVow::Analysis::Types.narrow_nullable('Integer?', variable: 'value', predicate: 'other.nil?', branch: :then)

    narrowed = check(<<~RBV)
      # rubyvow: 1
      class T22NullableGuard
        verified def self.identity(value: Integer?) -> Integer
          requires value != nil
          ensures result == value
          value
        end
      end
    RBV
    assert_equal 'SMT_VALID', narrowed[:status], narrowed.inspect
    assert_equal 'SMT_VALID', narrowed[:obligations].first[:status]
  end

  def test_positive_newtype_and_refinement_constraints_are_in_the_solver_domain
    report = check(<<~RBV)
      # rubyvow: 1
      type Positive = Integer where self > 0
      newtype TenantId = Positive
      class T22Positive
        verified def self.copy(tenant: TenantId) -> TenantId
          ensures result == tenant
          tenant
        end
      end
    RBV
    assert_equal 'SMT_VALID', report[:status], report.inspect
    assert_equal 2, report[:obligations].length
    assert report[:obligations].all? { |o| o[:status] == 'SMT_VALID' }
    assert_includes report[:obligations].last[:claim], 'return type refinement'
    assert_equal 'unsat', report[:obligations].last.dig(:evidence, :z3).lines.last.strip
  end

  def test_contradictory_user_clause_conflicts_with_refined_parameter_domain
    report = check(<<~RBV)
      # rubyvow: 1
      type Positive = Integer where self > 0
      class T22Refinement
        verified def self.copy(value: Positive) -> Positive
          requires value < 0
          ensures result == value
          value
        end
      end
    RBV
    assert_equal 'ERROR', report[:status]
    assert_includes report[:reason_codes], 'CONTRADICTORY_PRECONDITION'
  end

  def test_cyclic_and_unknown_aliases_fail_without_recursive_type_resolution
    cycle = check(<<~RBV)
      # rubyvow: 1
      type First = Second
      type Second = First
      class T22Cycle
        verified def self.id(value: First) -> First
          ensures result == value
          value
        end
      end
    RBV
    assert_equal 'ERROR', cycle[:status]
    assert_includes cycle[:reason_codes], 'CYCLIC_TYPE'

    unknown = check(<<~RBV)
      # rubyvow: 1
      type Local = MissingType
      class T22Unknown
        verified def self.id(value: Local) -> Local
          ensures result == value
          value
        end
      end
    RBV
    assert_equal 'ERROR', unknown[:status]
    assert_includes unknown[:reason_codes], 'UNKNOWN_TYPE'
  end

  private

  def check(source)
    Dir.mktmpdir('rubyvow-t22') do |dir|
      path = File.join(dir, 'types.rbv')
      File.write(path, "# rubyvow: 1\n#{source}")
      RubyVow::Core.check(path)
    end
  end
end
