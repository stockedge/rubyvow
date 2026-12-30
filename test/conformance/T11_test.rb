# frozen_string_literal: true

require "minitest/autorun"

class T11Test < Minitest::Test
  def allowed?(same_tenant:, admin:, owner:)
    same_tenant && (admin || owner)
  end

  def test_all_eight_tenant_admin_owner_combinations_match_independent_oracle
    observed = []
    [false, true].repeated_permutation(3) do |same_tenant, admin, owner|
      expected = same_tenant && (admin || owner)
      actual = allowed?(same_tenant: same_tenant, admin: admin, owner: owner)
      assert_equal expected, actual, [same_tenant, admin, owner].inspect
      observed << [same_tenant, admin, owner] if actual
    end
    assert_equal [
      [true, false, true], [true, true, false], [true, true, true]
    ], observed
    assert_equal 3, observed.length
  end
end
