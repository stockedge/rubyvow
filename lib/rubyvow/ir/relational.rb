# frozen_string_literal: true

module RubyVow
  module IR
    # Typed finite relation model for the RV18 SQL subset. It preserves bag
    # multiplicity and models SQL WHERE truth (only true rows survive).
    module Relational
      TYPES = {
        "Integer" => ->(value) { primitive_instance?(value, Integer) },
        "Bool" => ->(value) { boolean_value?(value) },
        "String" => ->(value) { primitive_instance?(value, String) }
      }.freeze
      module_function

      # Relation values cross an input boundary. Do not ask an untrusted
      # object's overridable `is_a?`, `==`, or `nil?` methods whether it is a
      # primitive. Use VM primitive identity/type checks and copy String
      # subclasses into a base String before the model observes them.
      def primitive_instance?(value, type)
        Object.instance_method(:is_a?).bind_call(value, type)
      rescue TypeError
        false
      end

      def identical?(value, expected)
        BasicObject.instance_method(:equal?).bind_call(value, expected)
      rescue TypeError
        false
      end

      def nil_value?(value)
        identical?(value, nil)
      end

      def boolean_value?(value)
        identical?(value, true) || identical?(value, false)
      end

      def normalize_typed_value(type, value)
        return nil if nil_value?(value)
        valid = TYPES.fetch(type.to_s).call(value)
        raise TypeError, "expected #{type}" unless valid
        type.to_s == "String" ? String.new(value).freeze : value
      end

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
            if Relational.nil_value?(value)
              raise TypeError, "#{name}.#{column} cannot be NULL" unless attributes[:nullable]
              normalized[column] = nil
              next
            end
            normalized[column] = Relational.normalize_typed_value(attributes[:type], value)
          end
          normalized.freeze
        end
      end

      class Parameter
        attr_reader :name, :type, :nullable

        def initialize(name:, type:, nullable: false)
          raise ArgumentError, "relation parameter name is invalid" unless name.is_a?(String) && name.match?(/\A[a-z_]\w*\z/)
          raise ArgumentError, "unsupported relation parameter type" unless Relational::TYPES.key?(type.to_s)
          raise TypeError, "relation parameter nullable flag must be Bool" unless [true, false].include?(nullable)
          @name = name.freeze
          @type = type.to_s.freeze
          @nullable = nullable
          freeze
        end
      end

      class Table
        attr_reader :schema, :rows

        def initialize(schema, rows, references: {})
          raise TypeError, "expected Relational::Schema" unless schema.is_a?(Schema)
          @schema = schema
          @references = references.transform_keys(&:to_s)
          @rows = rows.map { |row| schema.validate_row!(row) }.freeze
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
          @rows = candidate.freeze
          indices.length
        end
      end

      class Relation
        attr_reader :table, :predicates

        def initialize(table, predicates = [])
          raise TypeError, "expected Relational::Table" unless Relational.primitive_instance?(table, Table)
          raise TypeError, "relation predicates must be an Array" unless Relational.primitive_instance?(predicates, Array)
          @table = table
          @predicates = Array.new(predicates).map { |predicate| normalize_predicate(predicate) }.freeze
          freeze
        end

        def where(criteria)
          raise TypeError, "where criteria must be a Hash" unless criteria.is_a?(Hash)
          normalized = criteria.to_h { |column, expected| [column.to_s, expected] }
          check_columns!(normalized.keys)
          normalized.each do |column, expected|
            type = table.schema.columns.fetch(column).fetch(:type)
            expected = if Relational.nil_value?(expected)
                         nil
                       else
                         begin
                           Relational.normalize_typed_value(type, expected)
                         rescue TypeError
                           raise TypeError, "#{table.schema.name}.#{column} where value expects #{type}"
                         end
                       end
            normalized[column] = expected
          end
          self.class.new(table, predicates + normalized.map { |column, expected| [:eq, column, expected].freeze })
        end

        def where_param(column, name:)
          column = column.to_s
          check_columns!([column])
          attributes = table.schema.columns.fetch(column)
          parameter = Parameter.new(name: name.to_s, type: attributes.fetch(:type), nullable: attributes.fetch(:nullable))
          prior = parameters.find { |item| item.name == parameter.name }
          if prior && [prior.type, prior.nullable] != [parameter.type, parameter.nullable]
            raise TypeError, "relation parameter #{parameter.name} is used with incompatible column types"
          end
          self.class.new(table, predicates + [[:eq, column, parameter].freeze])
        end

        def parameters
          predicates.filter_map do |predicate|
            predicate[2] if predicate[0] == :eq && Relational.primitive_instance?(predicate[2], Parameter)
          end.uniq(&:name).freeze
        end

        def where_range(column, minimum: nil, maximum: nil, exclusive: false)
          column = column.to_s
          check_columns!([column])
          raise TypeError, "range predicate requires Integer column" unless table.schema.columns.fetch(column).fetch(:type) == "Integer"
          [minimum, maximum].each do |bound|
            next if Relational.nil_value?(bound)
            raise TypeError, "range bound must be Integer" unless Relational::TYPES.fetch("Integer").call(bound)
          end
          self.class.new(table, predicates + [[:range, column, minimum, maximum, !!exclusive].freeze])
        end

        def merge(other)
          raise TypeError, "merge requires Relation" unless other.is_a?(Relation)
          raise ArgumentError, "merge relation must use the same table" unless other.table.equal?(table)
          left_parameters = parameters.to_h { |parameter| [parameter.name, parameter] }
          other.parameters.each do |parameter|
            prior = left_parameters[parameter.name]
            if prior && [prior.type, prior.nullable] != [parameter.type, parameter.nullable]
              raise TypeError, "conflicting relation parameter #{parameter.name}"
            end
          end
          left_equalities = predicates.select { |item| item[0] == :eq }.to_h { |_op, column, value| [column, value] }
          right_equalities = other.predicates.select { |item| item[0] == :eq }.to_h { |_op, column, value| [column, value] }
          conflicts = (left_equalities.keys & right_equalities.keys).select { |column| left_equalities[column] != right_equalities[column] }
          raise ArgumentError, "conflicting merge conditions: #{conflicts.join(', ')}" unless conflicts.empty?
          self.class.new(table, predicates + other.predicates.reject { |item| predicates.include?(item) })
        end

        def joins(other, left:, right:, parameters: {})
          raise TypeError, "joins requires Table" unless other.is_a?(Table)
          left_column = left.to_s
          right_column = right.to_s
          check_columns!([left_column])
          raise ArgumentError, "unknown joined column #{right_column}" unless other.schema.columns.key?(right_column)
          raise TypeError, "join columns have different types" unless table.schema.columns.fetch(left_column).fetch(:type) == other.schema.columns.fetch(right_column).fetch(:type)
          pairs = []
          selected_rows(parameters).each do |left_row|
            next if left_row.fetch(left_column).nil?
            other.rows.each do |right_row|
              value = right_row.fetch(right_column)
              next if value.nil? || left_row.fetch(left_column) != value
              pairs << { table.schema.name => left_row, other.schema.name => right_row }.freeze
            end
          end
          JoinRelation.new(pairs)
        end

        def to_a(parameters: {}) = selected_rows(parameters)
        def count(parameters: {}) = selected_indices(parameters).length
        def exists?(parameters: {}) = !selected_indices(parameters).empty?
        def pluck(column, parameters: {})
          column = column.to_s
          check_columns!([column])
          selected_rows(parameters).map { |row| row.fetch(column) }
        end

        # Without an order, find_by returns one permitted match. Callers should
        # compare it against the full match set rather than demand a row order.
        def find_by(criteria = nil, parameters: {}, **criteria_keywords)
          criteria = criteria_keywords if criteria.nil? && !criteria_keywords.empty?
          raise ArgumentError, "find_by criteria must be a Hash" unless criteria.is_a?(Hash)
          where(criteria).to_a(parameters: parameters).first
        end

        def possible_find_by(criteria = nil, parameters: {}, **criteria_keywords)
          criteria = criteria_keywords if criteria.nil? && !criteria_keywords.empty?
          raise ArgumentError, "find_by criteria must be a Hash" unless criteria.is_a?(Hash)
          where(criteria).to_a(parameters: parameters)
        end

        def update_all(assignments = nil, parameters: {}, **keyword_assignments)
          assignments = keyword_assignments if assignments.nil? && !keyword_assignments.empty?
          raise ArgumentError, "update_all assignments must be a Hash" unless assignments.is_a?(Hash)
          table.update_rows(selected_indices(parameters), assignments)
        end

        private

        def normalize_predicate(predicate)
          unless Relational.primitive_instance?(predicate, Array)
            raise TypeError, "relation predicate must be a nonempty Array"
          end
          predicate = Array.new(predicate)
          raise TypeError, "relation predicate must be a nonempty Array" if predicate.empty?
          operation = predicate.fetch(0)
          column = predicate.fetch(1)
          unless Relational.primitive_instance?(column, String) || Relational.primitive_instance?(column, Symbol)
            raise TypeError, "relation predicate column must be a String or Symbol"
          end
          column = if Relational.primitive_instance?(column, Symbol)
                     Symbol.instance_method(:to_s).bind_call(column)
                   else
                     String.new(column)
                   end
          raise ArgumentError, "unknown column in relation predicate" unless table.schema.columns.key?(column)
          attributes = table.schema.columns.fetch(column)
          case operation
          when :eq
            raise ArgumentError, "equality predicate must have three fields" unless predicate.length == 3
            value = predicate.fetch(2)
            if Relational.primitive_instance?(value, Parameter)
              unless value.type == attributes.fetch(:type) && value.nullable == attributes.fetch(:nullable)
                raise TypeError, "relation parameter #{value.name} differs from its column type"
              end
            elsif !Relational.nil_value?(value)
              value = Relational.normalize_typed_value(attributes.fetch(:type), value)
            else
              value = nil
            end
            [:eq, column.freeze, value].freeze
          when :range
            raise ArgumentError, "range predicate must have five fields" unless predicate.length == 5
            raise TypeError, "range predicate requires Integer column" unless attributes.fetch(:type) == "Integer"
            minimum = normalize_range_bound(predicate.fetch(2))
            maximum = normalize_range_bound(predicate.fetch(3))
            exclusive = predicate.fetch(4)
            raise TypeError, "range exclusivity must be Bool" unless Relational.boolean_value?(exclusive)
            [:range, column.freeze, minimum, maximum, exclusive].freeze
          else
            raise ArgumentError, "unsupported relation predicate"
          end
        rescue IndexError
          raise ArgumentError, "relation predicate is incomplete"
        end

        def normalize_range_bound(value)
          return nil if Relational.nil_value?(value)
          Relational.normalize_typed_value("Integer", value)
        end

        def check_columns!(names)
          unknown = names - table.schema.columns.keys
          raise ArgumentError, "unknown columns for #{table.schema.name}: #{unknown.join(', ')}" unless unknown.empty?
        end

        def selected_indices(parameters = {})
          bound_parameters = validate_parameters!(parameters)
          table.rows.each_index.select do |index|
            row = table.rows.fetch(index)
            predicates.all? { |predicate| evaluate_predicate(predicate, row, bound_parameters) }
          end
        end

        def selected_rows(parameters = {}) = selected_indices(parameters).map { |index| table.rows.fetch(index) }

        def evaluate_predicate(predicate, row, parameters)
          case predicate[0]
          when :eq
            _op, column, expected = predicate
            if Relational.primitive_instance?(expected, Parameter)
              expected = parameters.fetch(expected.name)
              valid = Relational.nil_value?(expected) ? predicate[2].nullable : Relational::TYPES.fetch(predicate[2].type).call(expected)
              raise TypeError, "relation parameter #{predicate[2].name} expects #{predicate[2].type}" unless valid
              expected = Relational.normalize_typed_value(predicate[2].type, expected) unless Relational.nil_value?(expected)
            end
            value = row.fetch(column)
            Relational.nil_value?(expected) ? Relational.nil_value?(value) : (!Relational.nil_value?(value) && value == expected)
          when :range
            _op, column, minimum, maximum, exclusive = predicate
            value = row.fetch(column)
            next_false = Relational.nil_value?(value)
            next_false ||= minimum && (exclusive ? value <= minimum : value < minimum)
            next_false ||= maximum && (exclusive ? value >= maximum : value > maximum)
            !next_false
          else false
          end
        end

        def validate_parameters!(values)
          raise TypeError, "relation parameters must be a Hash" unless values.is_a?(Hash)
          unless values.keys.all? { |key| key.is_a?(String) || key.is_a?(Symbol) }
            raise TypeError, "relation parameter names must be Strings or Symbols"
          end
          names = values.keys.map(&:to_s)
          raise ArgumentError, "duplicate relation parameter binding" unless names.uniq.length == names.length
          required = self.parameters.map(&:name)
          missing = required - names
          extra = names - required
          raise ArgumentError, "missing relation parameters: #{missing.join(', ')}" unless missing.empty?
          raise ArgumentError, "unknown relation parameters: #{extra.join(', ')}" unless extra.empty?
          required.to_h do |name|
            parameter = self.parameters.find { |item| item.name == name }
            key = values.key?(name) ? name : name.to_sym
            value = values.fetch(key)
            valid = Relational.nil_value?(value) ? parameter.nullable : Relational::TYPES.fetch(parameter.type).call(value)
            raise TypeError, "relation parameter #{name} expects #{parameter.type}" unless valid
            value = Relational.normalize_typed_value(parameter.type, value) unless Relational.nil_value?(value)
            [name, value]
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

      # Emits a small Lean model directly from typed relation IR. The source
      # predicates and row fields are taken from Schema and Relation, not from a
      # separately supplied theorem model.
      class LeanModel
        LEAN_TYPES = { "Integer" => "Int", "Bool" => "Bool", "String" => "String" }.freeze

        def initialize(relation:, claim_column:, parameter_name:)
          raise TypeError, "expected Relational::Relation" unless Relational.primitive_instance?(relation, Relation)
          @relation = relation
          @schema = relation.table.schema
          @claim_column = claim_column.to_s
          raise ArgumentError, "claim column is missing" unless @schema.columns.key?(@claim_column)
          field_names = @schema.columns.keys.map { |column| field_name(column) }
          raise ArgumentError, "column names collide in the Lean model" unless field_names.uniq.length == field_names.length
          claim = Parameter.new(name: parameter_name.to_s,
            type: @schema.columns.fetch(@claim_column).fetch(:type),
            nullable: @schema.columns.fetch(@claim_column).fetch(:nullable))
          existing = relation.parameters.find { |item| item.name == claim.name }
          raise TypeError, "claim parameter type differs from the relation" if existing && [existing.type, existing.nullable] != [claim.type, claim.nullable]
          @claim_parameter = existing || claim
          @parameters = (relation.parameters + [@claim_parameter]).uniq(&:name).freeze
          raise ArgumentError, "relation predicate count is unsupported" if relation.predicates.any? { |predicate| !%i[eq range].include?(predicate[0]) }
          if relation.predicates.any? { |predicate| predicate[0] == :range && @schema.columns.fetch(predicate[1]).fetch(:nullable) }
            raise ArgumentError, "nullable range predicates are unsupported in the Lean relation model"
          end
          freeze
        end

        def source
          "import Std\n\n" + definitions + preservation_theorem
        end

        def deletion_witness_source(parameters:, row:)
          checked_row = @schema.validate_row!(row)
          bound = normalize_parameters(parameters)
          row_value = "{ " + @schema.columns.keys.map do |column|
            "#{field_name(column)} := #{lean_value(checked_row.fetch(column), @schema.columns.fetch(column))}"
          end.join(", ") + " }"
          claim = bound.fetch(@claim_parameter.name)
          <<~LEAN
            import Std

            #{definitions}
            theorem rv18RemovedPredicateWitness :
                ∃ row : Rv18Row, row ∈ rv18Select #{lean_arguments(bound)} [#{row_value}] ∧
                  row.#{field_name(@claim_column)} ≠ #{lean_value(claim, @schema.columns.fetch(@claim_column))} := by
              refine ⟨#{row_value}, ?_, by decide⟩
              simp [rv18Select, rv18Predicate]
          LEAN
        end

        private

        def definitions
          fields = @schema.columns.map do |column, attributes|
            "  #{field_name(column)} : #{lean_type(attributes)}"
          end
          parameters = parameter_binders
          predicates = @relation.predicates.map { |predicate| lean_predicate(predicate) }
          body = predicates.empty? ? "true" : predicates.map { |item| "(#{item})" }.join(" && ")
          <<~LEAN
            structure Rv18Row where
            #{fields.join("\n")}
            deriving DecidableEq, Repr

            def rv18Predicate #{parameters} (row : Rv18Row) : Bool :=
              #{body}

            def rv18Select #{parameters} (rows : List Rv18Row) : List Rv18Row :=
              rows.filter (fun row => rv18Predicate #{lean_argument_names} row)
          LEAN
        end

        def preservation_theorem
          claim_index = @relation.predicates.index do |predicate|
            predicate[0] == :eq && predicate[1] == @claim_column &&
              Relational.primitive_instance?(predicate[2], Parameter) && predicate[2].name == @claim_parameter.name
          end
          parameters = parameter_binders
          theorem_args = [parameters, "(rows : List Rv18Row)", "(row : Rv18Row)",
            "(member : row ∈ rv18Select #{lean_argument_names} rows)"].reject(&:empty?).join(" ")
          projection = if claim_index.nil?
                         "member.2"
                       elsif @relation.predicates.length == 1
                         "member.2"
                       elsif claim_index == @relation.predicates.length - 1
                         "member.2" + ".2" * (@relation.predicates.length - 1)
                       else
                         "member.2" + ".2" * claim_index + ".1"
                       end
          <<~LEAN
            theorem rv18PreservesClaim #{theorem_args} :
                row.#{field_name(@claim_column)} = #{lean_parameter_name(@claim_parameter)} := by
              simp [rv18Select, rv18Predicate] at member
              exact #{projection}
          LEAN
        end

        def parameter_binders
          @parameters.map { |parameter| "(#{lean_parameter_name(parameter)} : #{lean_parameter_type(parameter)})" }.join(" ")
        end

        def lean_argument_names
          @parameters.map { |parameter| lean_parameter_name(parameter) }.join(" ")
        end

        def lean_arguments(values)
          @parameters.map do |parameter|
            lean_value(values.fetch(parameter.name), { type: parameter.type, nullable: parameter.nullable })
          end.join(" ")
        end

        def normalize_parameters(values)
          raise TypeError, "Lean model parameters must be a Hash" unless values.is_a?(Hash)
          unless values.keys.all? { |key| key.is_a?(String) || key.is_a?(Symbol) }
            raise TypeError, "Lean model parameter names must be Strings or Symbols"
          end
          names = values.keys.map(&:to_s)
          raise ArgumentError, "duplicate Lean model parameter binding" unless names.uniq.length == names.length
          required = @parameters.map(&:name)
          raise ArgumentError, "missing Lean model parameters: #{(required - names).join(', ')}" unless (required - names).empty?
          raise ArgumentError, "unknown Lean model parameters: #{(names - required).join(', ')}" unless (names - required).empty?
          @parameters.to_h do |parameter|
            key = values.key?(parameter.name) ? parameter.name : parameter.name.to_sym
            raise ArgumentError, "missing Lean model parameter #{parameter.name}" unless values.key?(key)
            value = values.fetch(key)
            valid = Relational.nil_value?(value) ? parameter.nullable : Relational::TYPES.fetch(parameter.type).call(value)
            raise TypeError, "Lean model parameter #{parameter.name} expects #{parameter.type}" unless valid
            value = Relational.normalize_typed_value(parameter.type, value) unless Relational.nil_value?(value)
            [parameter.name, value]
          end
        end

        def lean_predicate(predicate)
          case predicate[0]
          when :eq
            _operation, column, expected = predicate
            value = if Relational.primitive_instance?(expected, Parameter)
                      raise TypeError, "unregistered relation parameter #{expected.name}" unless @parameters.any? { |item| item.name == expected.name && item.type == expected.type }
                      lean_parameter_name(expected)
                    else
                      lean_value(expected, @schema.columns.fetch(column))
                    end
            "row.#{field_name(column)} == #{value}"
          when :range
            _operation, column, minimum, maximum, exclusive = predicate
            clauses = []
            clauses << "decide (#{lean_value(minimum, @schema.columns.fetch(column))} #{exclusive ? "<" : "≤"} row.#{field_name(column)})" unless Relational.nil_value?(minimum)
            clauses << "decide (row.#{field_name(column)} #{exclusive ? "<" : "≤"} #{lean_value(maximum, @schema.columns.fetch(column))})" unless Relational.nil_value?(maximum)
            clauses.empty? ? "true" : clauses.join(" && ")
          end
        end

        def lean_type(attributes)
          type = LEAN_TYPES.fetch(attributes.fetch(:type))
          attributes.fetch(:nullable) ? "Option #{type}" : type
        end

        def lean_parameter_type(parameter)
          attributes = @schema.columns.find { |_column, item| item.fetch(:type) == parameter.type && item.fetch(:nullable) == parameter.nullable }&.last
          raise ArgumentError, "parameter schema type is missing" unless attributes
          lean_type(attributes)
        end

        def lean_value(value, attributes)
          value = if Relational.nil_value?(value)
                    nil
                  else
                    Relational.normalize_typed_value(attributes.fetch(:type), value)
                  end
          type = LEAN_TYPES.fetch(attributes.fetch(:type))
          value_source = case value
                         when nil then "none"
                         when Integer then value.negative? ? "(-#{-value})" : value.to_s
                         when true then "true"
                         when false then "false"
                         when String
                           chars = String.instance_method(:codepoints).bind_call(value).map { |codepoint| "Char.ofNat #{codepoint}" }.join(", ")
                           value.empty? ? "\"\"" : "String.ofList [#{chars}]"
                         else raise TypeError, "unsupported Lean model literal #{value.class}"
                         end
          if attributes.fetch(:nullable)
            Relational.nil_value?(value) ? "(none : Option #{type})" : "(some #{value_source} : Option #{type})"
          else
            raise TypeError, "nil for non-null Lean field" if Relational.nil_value?(value)
            value_source
          end
        end

        def field_name(column)
          parts = column.to_s.split("_")
          name = parts.first.to_s + parts.drop(1).map(&:capitalize).join
          raise ArgumentError, "column name cannot be mapped into Lean" unless name.match?(/\A[a-zA-Z_]\w*\z/)
          "column#{name[0].upcase}#{name[1..]}"
        end

        def lean_parameter_name(parameter)
          "param_#{parameter.name}"
        end
      end
    end
  end
end
