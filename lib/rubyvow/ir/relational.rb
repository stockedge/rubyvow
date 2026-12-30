# frozen_string_literal: true

module RubyVow
  module IR
    # Typed finite relation model for the RV18 SQL subset. It preserves bag
    # multiplicity and models SQL WHERE truth (only true rows survive).
    module Relational
      TYPES = {
        "Integer" => ->(value) { value.is_a?(Integer) },
        "Bool" => ->(value) { value == true || value == false },
        "String" => ->(value) { value.is_a?(String) }
      }.freeze
      module_function

      class Schema
        attr_reader :name, :columns, :primary_key, :unique_keys, :foreign_keys

        def initialize(name:, columns:, primary_key: "id", unique_keys: [], foreign_keys: {})
          raise ArgumentError, "schema name must be a String" unless name.is_a?(String) && !name.empty?
          raise ArgumentError, "columns must be a nonempty Hash" unless columns.is_a?(Hash) && !columns.empty?
          @name = name.freeze
          @columns = columns.to_h do |column, attributes|
            raise ArgumentError, "column attributes must be a Hash" unless attributes.is_a?(Hash)
            type = attributes.fetch(:type) { attributes.fetch("type") }
            nullable = attributes.fetch(:nullable, attributes.fetch("nullable", true))
            unique = attributes.fetch(:unique, attributes.fetch("unique", false))
            raise ArgumentError, "unsupported relation column type #{type.inspect}" unless Relational::TYPES.key?(type.to_s)
            raise ArgumentError, "nullable/unique must be Bool" unless [true, false].include?(nullable) && [true, false].include?(unique)
            [column.to_s.freeze, { type: type.to_s.freeze, nullable: nullable, unique: unique }.freeze]
          end.freeze
          @primary_key = primary_key&.to_s&.freeze
          raise ArgumentError, "primary key is not declared" if @primary_key && !@columns.key?(@primary_key)
          declared_unique = columns.filter_map do |column, attributes|
            flagged = attributes.is_a?(Hash) && (attributes[:unique] == true || attributes["unique"] == true)
            [column.to_s].freeze if flagged
          end
          primary_unique = @primary_key ? [[@primary_key].freeze] : []
          @unique_keys = (unique_keys.map { |key| Array(key).map(&:to_s).freeze } + declared_unique + primary_unique).uniq.freeze
          raise ArgumentError, "unique key references unknown column" unless @unique_keys.flatten.all? { |key| @columns.key?(key) }
          @foreign_keys = foreign_keys.to_h { |column, target| [column.to_s.freeze, target.to_s.freeze] }.freeze
          raise ArgumentError, "foreign key references unknown column" unless @foreign_keys.keys.all? { |column| @columns.key?(column) }
          freeze
        end

        def validate_row!(row)
          raise TypeError, "#{name} row must be a Hash" unless row.is_a?(Hash)
          normalized = row.to_h { |column, value| [column.to_s, value] }
          raise ArgumentError, "#{name} row has unknown columns" unless (normalized.keys - columns.keys).empty?
          missing = columns.keys - normalized.keys
          raise ArgumentError, "#{name} row is missing columns: #{missing.join(', ')}" unless missing.empty?
          columns.each do |column, attributes|
            value = normalized.fetch(column)
            next if value.nil? && attributes[:nullable]
            raise TypeError, "#{name}.#{column} cannot be NULL" if value.nil?
            valid = Relational::TYPES.fetch(attributes[:type]).call(value)
            raise TypeError, "#{name}.#{column} expects #{attributes[:type]}" unless valid
          end
          normalized.freeze
        end
      end

      class Table
        attr_reader :schema, :rows

        def initialize(schema, rows, references: {})
          raise TypeError, "expected Relational::Schema" unless schema.is_a?(Schema)
          @schema = schema
          @references = references.transform_keys(&:to_s)
          @rows = rows.map { |row| schema.validate_row!(row) }
          validate_constraints!(@rows)
        end

        def relation = Relation.new(self)

        def validate_constraints!(candidate_rows)
          schema.unique_keys.each do |key_columns|
            seen = {}
            candidate_rows.each do |row|
              key = key_columns.map { |column| row.fetch(column) }
              next if key.any?(&:nil?)
              raise ArgumentError, "unique constraint violation on #{schema.name}(#{key_columns.join(',')})" if seen[key]
              seen[key] = true
            end
          end
          schema.foreign_keys.each do |column, target_name|
            target = @references[target_name]
            raise ArgumentError, "missing relation for foreign key target #{target_name}" unless target.is_a?(Table)
            target_column = target.schema.primary_key
            candidate_rows.each do |row|
              value = row.fetch(column)
              next if value.nil?
              unless target.rows.any? { |target_row| target_row.fetch(target_column) == value }
                raise ArgumentError, "foreign key violation on #{schema.name}.#{column}"
              end
            end
          end
          true
        end

        def update_rows(indices, assignments)
          updates = assignments.to_h { |column, value| [column.to_s, value] }
          raise ArgumentError, "update_all assignments must be nonempty" if updates.empty?
          raise ArgumentError, "update_all references unknown columns" unless updates.keys.all? { |column| schema.columns.key?(column) }
          candidate = rows.each_with_index.map do |row, index|
            indices.include?(index) ? schema.validate_row!(row.merge(updates)) : row
          end
          validate_constraints!(candidate)
          @rows = candidate
          indices.length
        end
      end

      class Relation
        attr_reader :table, :predicates

        def initialize(table, predicates = [])
          @table = table
          @predicates = predicates.freeze
          freeze
        end

        def where(criteria)
          raise TypeError, "where criteria must be a Hash" unless criteria.is_a?(Hash)
          normalized = criteria.to_h { |column, expected| [column.to_s, expected] }
          check_columns!(normalized.keys)
          normalized.each do |column, expected|
            type = table.schema.columns.fetch(column).fetch(:type)
            if !expected.nil? && !Relational::TYPES.fetch(type).call(expected)
              raise TypeError, "#{table.schema.name}.#{column} where value expects #{type}"
            end
          end
          self.class.new(table, predicates + normalized.map { |column, expected| [:eq, column, expected].freeze })
        end

        def where_range(column, minimum: nil, maximum: nil, exclusive: false)
          column = column.to_s
          check_columns!([column])
          raise TypeError, "range predicate requires Integer column" unless table.schema.columns.fetch(column).fetch(:type) == "Integer"
          [minimum, maximum].compact.each { |bound| raise TypeError, "range bound must be Integer" unless bound.is_a?(Integer) }
          self.class.new(table, predicates + [[:range, column, minimum, maximum, !!exclusive].freeze])
        end

        def merge(other)
          raise TypeError, "merge requires Relation" unless other.is_a?(Relation)
          raise ArgumentError, "merge relation must use the same table" unless other.table.equal?(table)
          left_equalities = predicates.select { |item| item[0] == :eq }.to_h { |_op, column, value| [column, value] }
          right_equalities = other.predicates.select { |item| item[0] == :eq }.to_h { |_op, column, value| [column, value] }
          conflicts = (left_equalities.keys & right_equalities.keys).select { |column| left_equalities[column] != right_equalities[column] }
          raise ArgumentError, "conflicting merge conditions: #{conflicts.join(', ')}" unless conflicts.empty?
          self.class.new(table, predicates + other.predicates.reject { |item| predicates.include?(item) })
        end

        def joins(other, left:, right:)
          raise TypeError, "joins requires Table" unless other.is_a?(Table)
          left_column = left.to_s
          right_column = right.to_s
          check_columns!([left_column])
          raise ArgumentError, "unknown joined column #{right_column}" unless other.schema.columns.key?(right_column)
          raise TypeError, "join columns have different types" unless table.schema.columns.fetch(left_column).fetch(:type) == other.schema.columns.fetch(right_column).fetch(:type)
          pairs = []
          selected_rows.each do |left_row|
            next if left_row.fetch(left_column).nil?
            other.rows.each do |right_row|
              value = right_row.fetch(right_column)
              next if value.nil? || left_row.fetch(left_column) != value
              pairs << { table.schema.name => left_row, other.schema.name => right_row }.freeze
            end
          end
          JoinRelation.new(pairs)
        end

        def to_a = selected_rows
        def count = selected_indices.length
        def exists? = !selected_indices.empty?
        def pluck(column)
          column = column.to_s
          check_columns!([column])
          selected_rows.map { |row| row.fetch(column) }
        end

        # Without an order, find_by returns one permitted match. Callers should
        # compare it against the full match set rather than demand a row order.
        def find_by(criteria)
          where(criteria).to_a.first
        end

        def possible_find_by(criteria) = where(criteria).to_a

        def update_all(assignments)
          table.update_rows(selected_indices, assignments)
        end

        private

        def check_columns!(names)
          unknown = names - table.schema.columns.keys
          raise ArgumentError, "unknown columns for #{table.schema.name}: #{unknown.join(', ')}" unless unknown.empty?
        end

        def selected_indices
          table.rows.each_index.select do |index|
            row = table.rows.fetch(index)
            predicates.all? { |predicate| evaluate_predicate(predicate, row) }
          end
        end

        def selected_rows = selected_indices.map { |index| table.rows.fetch(index) }

        def evaluate_predicate(predicate, row)
          case predicate[0]
          when :eq
            _op, column, expected = predicate
            value = row.fetch(column)
            expected.nil? ? value.nil? : (!value.nil? && value == expected)
          when :range
            _op, column, minimum, maximum, exclusive = predicate
            value = row.fetch(column)
            next_false = value.nil?
            next_false ||= minimum && (exclusive ? value <= minimum : value < minimum)
            next_false ||= maximum && (exclusive ? value >= maximum : value > maximum)
            !next_false
          else false
          end
        end
      end

      class JoinRelation
        def initialize(rows)
          @rows = rows.freeze
          freeze
        end
        def to_a = @rows.dup
        def count = @rows.length
        def pluck(table_name, column) = @rows.map { |row| row.fetch(table_name.to_s).fetch(column.to_s) }
      end
    end
  end
end
