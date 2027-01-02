# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/rails/snapshot"

class RailsSnapshotTest < Minitest::Test
  Record = Struct.new(:id, :tenant_id, :name, :hidden)

  def test_capture_copies_only_declared_values_and_freezes_them
    source = Record.new(1, 9, +"Ada", "not captured")
    snapshot = RubyVow::Rails::Snapshot.new(source_class: Record, attributes: %i[id tenant_id name], types: { id: Integer, tenant_id: Integer, name: String })
    value = snapshot.capture!(source)
    source.name << " changed"
    assert_equal "Ada", value.name
    assert_equal %i[id name tenant_id], value.to_h.keys.sort
    assert_raises(RubyVow::Rails::SnapshotError) { value.hidden }
  end

  def test_rejects_missing_or_nil_values_and_mutable_objects
    snapshot = RubyVow::Rails::Snapshot.new(source_class: Record, attributes: %i[id tenant_id], types: { id: Integer, tenant_id: Integer })
    assert_raises(RubyVow::Rails::SnapshotError) { snapshot.capture!(Record.new(1, nil, nil, nil)) }
    other = Struct.new(:id, :tenant_id).new(1, 2)
    assert_raises(RubyVow::Rails::SnapshotError) { snapshot.capture!(other) }
  end
end
