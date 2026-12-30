# frozen_string_literal: true

class CreatePolicyRecords < ActiveRecord::Migration[8.0]
  def change
    create_table :users do |table|
      table.integer :tenant_id, null: false
      table.boolean :admin, null: false, default: false
      table.integer :owner_id
    end

    create_table :documents do |table|
      table.integer :tenant_id, null: false
      table.integer :owner_id, null: false
      table.string :status, null: false
    end
  end
end
