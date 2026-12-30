# frozen_string_literal: true

module RubyVow
  module Rails
    class SnapshotError < StandardError; end

    # Capture only named attributes, once and in declaration order. Primitive
    # values are copied into a frozen value object; unknown mutable objects,
    # missing attributes, and forbidden nil values fail closed.
    class Snapshot
      attr_reader :source_class, :attributes

      def initialize(source_class:, attributes:, nullable: [])
        @source_class = source_class
        raise ArgumentError, "attributes must be a non-empty Array" unless attributes.is_a?(Array) && !attributes.empty?
        @attributes = attributes.map(&:to_sym).freeze
        raise ArgumentError, "duplicate snapshot attribute" unless @attributes.uniq == @attributes
        @nullable = nullable.map(&:to_sym).freeze
        raise ArgumentError, "nullable attribute not declared" unless (@nullable - @attributes).empty?
      end

      def capture!(record)
        unless record.is_a?(source_class)
          raise SnapshotError, "expected #{source_class}, got #{record.class}"
        end
        values = {}
        attributes.each do |name|
          unless record.respond_to?(name)
            raise SnapshotError, "missing snapshot attribute #{name}"
          end
          value = record.public_send(name)
          if value.nil? && !@nullable.include?(name)
            raise SnapshotError, "#{name} must not be nil"
          end
          values[name] = copy_value(value, name)
        end
        Value.new(values)
      end

      private

      def copy_value(value, name)
        case value
        when NilClass, TrueClass, FalseClass, Integer, Float, Symbol
          value
        when String
          value.dup.freeze
        when Array
          value.map { |item| copy_value(item, name) }.freeze
        when Hash
          value.each_with_object({}) do |(key, item), out|
            out[copy_value(key, name)] = copy_value(item, name)
          end.freeze
        when Time
          value.dup.freeze
        else
          raise SnapshotError, "unsupported mutable value for #{name}: #{value.class}"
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
