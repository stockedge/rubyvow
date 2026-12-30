# frozen_string_literal: true

module RubyVow
  module IR
    # A tiny, total expression language for the integer kernel. Input is tokenized
    # independently of Ruby evaluation and then validated by Prism at the source site.
    class Expression
      Token = Struct.new(:kind, :value)
      PRECEDENCE = { '||' => 1, '&&' => 2, '==' => 3, '!=' => 3, '<' => 3, '<=' => 3, '>' => 3, '>=' => 3,
                     '+' => 4, '-' => 4, '*' => 5 }.freeze
      attr_reader :tree

      def initialize(text)
        @tokens = tokenize(text)
        @index = 0
        @tree = expression
        raise ParseError, "unexpected token #{@tokens[@index]&.value}" unless @index == @tokens.length
      end

      def evaluate(env)
        ev(tree, env)
      end

      def inferred_type(node = tree, environment = {})
        case node[0]
        when :integer then :integer
        when :nil then :nil
        when :var then %w[true false].include?(node[1]) ? :boolean : environment.fetch(node[1], :unknown)
        when :unary
          operand = inferred_type(node[2], environment)
          if operand == :nullable_unsafe
            :nullable_unsafe
          elsif node[1] == '!'
            :boolean
          elsif node[1] == '-' && operand == :integer
            :integer
          elsif node[1] == '-' && nullable_type?(operand)
            :nullable_unsafe
          else
            :integer
          end
        when :binary
          left = inferred_type(node[2], environment)
          right = inferred_type(node[3], environment)
          return :nullable_unsafe if [left, right].include?(:nullable_unsafe)
          return :nullable_unsafe if %w[+ - * < <= > >=].include?(node[1]) && [left, right].any? { |type| nullable_type?(type) }
          %w[&& || == != < <= > >=].include?(node[1]) ? :boolean : :integer
        end
      end

      def smt
        emit(tree, :smt)
      end

      def lean
        emit(tree, :lean)
      end

      private

      def nullable_type?(type)
        type == :nullable_integer || type.to_s.end_with?('?')
      end

      def tokenize(text)
        tokens = []
        i = 0
        while i < text.length
          if text[i] =~ /\s/
            i += 1
          elsif (m = text[i..].match(/\A(?:\d+|[a-zA-Z_]\w*)/))
            tokens << Token.new(m[0] =~ /\A\d/ ? :integer : :identifier, m[0]); i += m[0].length
          elsif (op = %w[&& || == != <= >= < > + - * ! ( )].find { |x| text[i..].start_with?(x) })
            tokens << Token.new(:operator, op); i += op.length
          else
            raise ParseError, "unsupported character at byte #{i}"
          end
        end
        tokens
      end

      def expression(min = 0)
        left = prefix
        while (t = @tokens[@index]) && PRECEDENCE.fetch(t.value, -1) >= min
          op = t.value; prec = PRECEDENCE[op]; @index += 1
          right = expression(prec + 1)
          left = [:binary, op, left, right]
        end
        left
      end

      def prefix
        t = @tokens[@index] or raise ParseError, 'expected expression'
        @index += 1
        return [:integer, Integer(t.value, 10)] if t.kind == :integer
        return [:nil] if t.kind == :identifier && t.value == 'nil'
        return [:var, t.value] if t.kind == :identifier && %w[true false].include?(t.value)
        return [:var, t.value] if t.kind == :identifier
        if t.value == '!' || t.value == '-'
          return [:unary, t.value, expression(6)]
        elsif t.value == '('
          e = expression
          raise ParseError, 'missing )' unless @tokens[@index]&.value == ')'
          @index += 1
          return e
        end
        raise ParseError, "unexpected #{t.value}"
      end

      def emit(node, language)
        case node[0]
        when :integer then node[1].to_s
        when :nil
          raise ParseError, 'nil is outside the Integer/Bool SMT kernel' if language == :smt
          'none'
        when :var then language == :smt ? node[1] : (node[1] == 'true' ? 'True' : node[1] == 'false' ? 'False' : node[1])
        when :unary
          op, a = node[1], emit(node[2], language)
          language == :smt ? (op == '!' ? "(not #{a})" : "(- #{a})") : (op == '!' ? "(¬ #{a})" : "(-#{a})")
        when :binary
          op, a, b = node[1], emit(node[2], language), emit(node[3], language)
          if language == :smt
            sop = { '&&' => 'and', '||' => 'or', '==' => '=', '!=' => 'distinct', '<' => '<', '<=' => '<=', '>' => '>', '>=' => '>=', '+' => '+', '-' => '-', '*' => '*' }.fetch(op)
          else
            sop = { '&&' => '∧', '||' => '∨', '==' => '=', '!=' => '≠', '<' => '<', '<=' => '≤', '>' => '>', '>=' => '≥', '+' => '+', '-' => '-', '*' => '*' }.fetch(op)
          end
          language == :smt ? "(#{sop} #{a} #{b})" : "(#{a} #{sop} #{b})"
        end
      end

      def ev(n, env)
        case n[0]
        when :integer then n[1]
        when :nil then nil
        when :var then n[1] == 'true' ? true : n[1] == 'false' ? false : env.fetch(n[1])
        when :unary then n[1] == '!' ? !ev(n[2], env) : -ev(n[2], env)
        when :binary
          op = n[1]; a = ev(n[2], env)
          return (a && ev(n[3], env)) if op == '&&'
          return (a || ev(n[3], env)) if op == '||'
          b = ev(n[3], env)
          { '==' => -> { a == b }, '!=' => -> { a != b }, '<' => -> { a < b }, '<=' => -> { a <= b }, '>' => -> { a > b }, '>=' => -> { a >= b }, '+' => -> { a + b }, '-' => -> { a - b }, '*' => -> { a * b } }.fetch(op).call
        end
      end
    end

    class ParseError < StandardError; end
  end
end
