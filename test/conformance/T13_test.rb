# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow/rails/snapshot"

class T13Test < Minitest::Test
  Record = Struct.new(:id, :tenant_id, :name, :unlisted)

  def test_snapshot_is_immutable_after_source_changes
    record = Record.new(1, 7, +"before", "hidden")
    snapshotter = RubyVow::Rails::Snapshot.new(source_class: Record, attributes: %i[id tenant_id name])
    snapshot = snapshotter.capture!(record)
    record.name.replace("after")
    record.tenant_id = 99
    assert_equal "before", snapshot.name
    assert_equal 7, snapshot.tenant_id
    assert snapshot.frozen?
    assert snapshot.name.frozen?
  end

  def test_nil_and_unlisted_or_unsupported_attributes_are_rejected
    snapshotter = RubyVow::Rails::Snapshot.new(source_class: Record, attributes: %i[id tenant_id name])
    assert_raises(RubyVow::Rails::SnapshotError) do
      snapshotter.capture!(Record.new(1, nil, "name", nil))
    end
    snapshot = snapshotter.capture!(Record.new(1, 7, "name", Object.new))
    assert_raises(RubyVow::Rails::SnapshotError) { snapshot.unlisted }

    nullable = RubyVow::Rails::Snapshot.new(
      source_class: Record, attributes: %i[id name], nullable: [:name]
    )
    assert_nil nullable.capture!(Record.new(1, 7, nil, nil)).name
  end
end
