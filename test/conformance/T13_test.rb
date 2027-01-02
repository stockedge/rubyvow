# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow/rails/snapshot"

class T13Test < Minitest::Test
  Record = Struct.new(:id, :tenant_id, :name, :unlisted)

  class CountedRecord
    attr_reader :reads

    def initialize(id, tenant_id, admin)
      @id, @tenant_id, @admin = id, tenant_id, admin
      @reads = []
    end

    %i[id tenant_id admin].each do |field|
      define_method(field) do
        reads << field
        instance_variable_get("@#{field}")
      end
    end
  end

  def test_snapshot_is_immutable_after_source_changes
    record = Record.new(1, 7, +"before", "hidden")
    snapshotter = RubyVow::Rails::Snapshot.new(source_class: Record, attributes: %i[id tenant_id name], types: { id: Integer, tenant_id: Integer, name: String })
    snapshot = snapshotter.capture!(record)
    record.name.replace("after")
    record.tenant_id = 99
    assert_equal "before", snapshot.name
    assert_equal 7, snapshot.tenant_id
    assert snapshot.frozen?
    assert snapshot.name.frozen?
  end

  def test_nil_and_unlisted_or_unsupported_attributes_are_rejected
    snapshotter = RubyVow::Rails::Snapshot.new(source_class: Record, attributes: %i[id tenant_id name], types: { id: Integer, tenant_id: Integer, name: String })
    assert_raises(RubyVow::Rails::SnapshotError) do
      snapshotter.capture!(Record.new(1, nil, "name", nil))
    end
    snapshot = snapshotter.capture!(Record.new(1, 7, "name", Object.new))
    assert_raises(RubyVow::Rails::SnapshotError) { snapshot.unlisted }

    nullable = RubyVow::Rails::Snapshot.new(
      source_class: Record, attributes: %i[id name], types: { id: Integer, name: String }, nullable: [:name]
    )
    assert_nil nullable.capture!(Record.new(1, 7, nil, nil)).name
  end

  def test_snapshot_checks_exact_field_types_and_reads_fields_once_in_declaration_order
    snapshotter = RubyVow::Rails::Snapshot.new(
      source_class: CountedRecord, attributes: %i[tenant_id admin id],
      types: { tenant_id: Integer, admin: :bool, id: Integer }
    )
    source = CountedRecord.new(7, 12, true)
    snapshot = snapshotter.capture!(source)
    assert_equal %i[tenant_id admin id], source.reads
    assert_equal 12, snapshot.tenant_id
    assert_equal true, snapshot.admin
    assert_raises(RubyVow::Rails::SnapshotError) do
      snapshotter.capture!(CountedRecord.new("12", 12, true))
    end
    assert_raises(RubyVow::Rails::SnapshotError) do
      snapshotter.capture!(CountedRecord.new(7, 12, 1))
    end
  end

  def test_schema_requires_an_exact_mapping_and_recursively_checks_container_shape
    assert_raises(ArgumentError) do
      RubyVow::Rails::Snapshot.new(source_class: Record, attributes: %i[id tenant_id], types: { id: Integer })
    end
    snapshotter = RubyVow::Rails::Snapshot.new(
      source_class: Record, attributes: [:unlisted], types: { unlisted: [:hash, String, [:array, Integer]] }
    )
    original = { "roles" => [1, 2] }
    captured = snapshotter.capture!(Record.new(1, 7, "name", original))
    original.fetch("roles") << 3
    assert_equal [1, 2], captured.unlisted.fetch("roles")
    assert captured.unlisted.frozen?
    assert captured.unlisted.fetch("roles").frozen?
    assert_raises(RubyVow::Rails::SnapshotError) do
      snapshotter.capture!(Record.new(1, 7, "name", { "roles" => ["admin"] }))
    end
    nullable_array = RubyVow::Rails::Snapshot.new(
      source_class: Record, attributes: [:unlisted], types: { unlisted: [:array, Integer] }, nullable: [:unlisted]
    )
    assert_raises(RubyVow::Rails::SnapshotError) do
      nullable_array.capture!(Record.new(1, 7, "name", [nil]))
    end
  end
end
