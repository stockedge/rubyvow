# frozen_string_literal: true

require "date"

module RubyVow
  module Rails
    class SnapshotError < StandardError; end

    # Capture only named attributes, once and in declaration order. Primitive
    # values are copied into a frozen value object; unknown mutable objects,
    # missing attributes, and forbidden nil values fail closed.
    class Snapshot
      attr_reader :source_class, :attributes

      def initialize(source_class:, attributes:, types:, nullable: [])
        @source_class = source_class
        raise ArgumentError, "source_class must be a Class" unless source_class.is_a?(Class)
        raise ArgumentError, "attributes must be a non-empty Array" unless attributes.is_a?(Array) && !attributes.empty?
        @attributes = attributes.map(&:to_sym).freeze
        raise ArgumentError, "duplicate snapshot attribute" unless @attributes.uniq == @attributes
        @nullable = nullable.map(&:to_sym).freeze
        raise ArgumentError, "nullable attribute not declared" unless (@nullable - @attributes).empty?
        raise ArgumentError, "types must declare every snapshot attribute" unless types.is_a?(Hash)
        normalized_types = types.each_with_object({}) do |(name, type), out|
          field = name.to_sym
          raise ArgumentError, "duplicate snapshot field type #{field}" if out.key?(field)
          out[field] = normalize_type(type)
        end
        raise ArgumentError, "snapshot types must exactly match attributes" unless normalized_types.keys.sort == @attributes.sort
        @types = @attributes.to_h { |name| [name, normalized_types.fetch(name)] }.freeze
      end

      def capture!(record)
        unless record.is_a?(source_class)
          raise SnapshotError, "expected #{source_class}, got #{record.class}"
        end
        values = {}
        attributes.each do |name|
          validate_source_attribute!(record, name)
          begin
            value = record.public_send(name)
            if value.nil? && !@nullable.include?(name)
              raise SnapshotError, "#{name} must not be nil"
            end
            values[name] = copy_value(value, @types.fetch(name), name, allow_nil: @nullable.include?(name))
          rescue SnapshotError
            raise
          rescue StandardError => error
            raise SnapshotError, "failed to read snapshot attribute #{name}: #{error.class}"
          end
        end
        Value.new(values)
      end

      private

      def normalize_type(type)
        return type if [Integer, String, Float, Symbol, Time, Date].include?(type)
        return :bool if type == :bool || type == "Bool"
        if type.is_a?(Array) && type.length == 2 && type.first == :array
          return [:array, normalize_type(type.last)].freeze
        end
        if type.is_a?(Array) && type.length == 3 && type.first == :hash
          return [:hash, normalize_type(type[1]), normalize_type(type[2])].freeze
        end
        raise ArgumentError, "unsupported snapshot field type #{type.inspect}"
      end

      def validate_source_attribute!(record, name)
        if defined?(::ActiveRecord::Base) && source_class <= ::ActiveRecord::Base
          if source_class.reflect_on_association(name)
            raise SnapshotError, "association #{name} cannot be captured as a snapshot field"
          end
          unless source_class.column_names.include?(name.to_s)
            raise SnapshotError, "missing snapshot column #{name}"
          end
          unless record.has_attribute?(name)
            raise SnapshotError, "snapshot column #{name} was not loaded"
          end
        elsif !record.respond_to?(name)
          raise SnapshotError, "missing snapshot attribute #{name}"
        end
      end

      def copy_value(value, type, name, allow_nil: false)
        return nil if value.nil? && allow_nil
        raise SnapshotError, "#{name} must not be nil" if value.nil?
        if type == :bool
          raise SnapshotError, "#{name} must be Bool" unless value == true || value == false
          value
        elsif type.is_a?(Array) && type.first == :array
          unless value.is_a?(Array)
            raise SnapshotError, "#{name} has the wrong shape"
          end
          value.map { |item| copy_value(item, type[1], name) }.freeze
        elsif type.is_a?(Array) && type.first == :hash
          unless value.is_a?(Hash)
            raise SnapshotError, "#{name} has the wrong shape"
          end
          value.each_with_object({}) do |(key, item), out|
            out[copy_value(key, type[1], name)] = copy_value(item, type[2], name)
          end.freeze
        elsif type.is_a?(Class)
          raise SnapshotError, "#{name} must be #{type}" unless value.is_a?(type)
          case value
          when String then value.dup.freeze
          when Time, Date then value.dup.freeze
          else value
          end
        else
          raise SnapshotError, "unsupported snapshot field type for #{name}"
        end
      end

      class Value
        def initialize(values)
          @values = values.freeze
          freeze
        end

        def [](name)
          @values.fetch(name.to_sym) { raise SnapshotError, "attribute not captured: #{name}" }
        end

        def method_missing(name, *args)
          return @values.fetch(name) if args.empty? && @values.key?(name)
          raise SnapshotError, "attribute not captured: #{name}" if args.empty?
          super
        end

        def respond_to_missing?(name, include_private = false) = @values.key?(name) || super
        def to_h = @values.dup.freeze
      end
    end
  end
end
