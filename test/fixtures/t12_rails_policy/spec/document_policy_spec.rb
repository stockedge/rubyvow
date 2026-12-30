# frozen_string_literal: true

RSpec.describe DocumentPolicy do
  {
    [false, false, false] => false,
    [false, false, true] => false,
    [false, true, false] => false,
    [false, true, true] => false,
    [true, false, false] => false,
    [true, false, true] => true,
    [true, true, false] => true,
    [true, true, true] => true
  }.each do |(same_tenant, admin, owner), expected|
    it "returns #{expected} for tenant=#{same_tenant}, admin=#{admin}, owner=#{owner}" do
      actor = Struct.new(:tenant_id, :admin, :id).new(same_tenant ? 1 : 2, admin, 7)
      document = Struct.new(:tenant_id, :owner_id).new(1, owner ? 7 : 9)
      expect(described_class.allowed?(actor, document)).to eq(expected)
    end
  end
end
