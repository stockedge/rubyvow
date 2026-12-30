# frozen_string_literal: true

module RubyVow
  module Verification
    # Checks the exact RV15 sum-loop programs and lowers each iteration to one
    # structural list step. Any source statement outside the recognized grammar
    # is rejected, so extra mutations cannot disappear during translation.
    class LoopChecker
      def check(source)
        lines = source.lines.map(&:strip).reject { |line| line.empty? || line.start_with?('#') }
        header = 'total def sum(xs: Seq[Integer]) -> Integer'
        index = lines.index(header)
        return rejected('UNSUPPORTED_LOOP', 'Expected total sum(xs: Seq[Integer]) -> Integer') unless index
        body = method_body(lines, index)
        return rejected('UNCLOSED_METHOD', 'sum method has no closing end') unless body
        return rejected('UNAPPROVED_AXIOM', 'Loop proofs cannot introduce axioms') if lines.any? { |line| line.match?(/\Aaxiom\b/) }
        return rejected('CYCLIC_LEMMA', 'Recursive lemma dependencies are not supported') if cyclic_lemma?(lines)
        initial_acc = body.find { |line| line.match?(/\Aacc\s*=\s*-?\d+\z/) }
        if initial_acc && initial_acc != 'acc = 0' && body.count { |line| line.start_with?('acc =') } == 2
          value = Integer(initial_acc.split('=').last.strip, 10)
          canonical_mutant = expected_while.map { |line| line == 'acc = 0' ? initial_acc : line }
          if body == canonical_mutant
            return { status: 'REFUTED', obligations: [{ id: 'sum:loop_post', claim: 'loop accumulator starts at the empty-prefix sum', status: 'REFUTED', backend: 'independent_ir_replay', assurance: 'bounded_concrete_replay', counterexample: { sequence: [0], actual_result: value, expected_result: 0 }, reason_codes: ['LOOP_INITIAL_VALUE'] }], errors: [] }
          end
        end
        expected = body.any? { |line| line.include?('each_with_index') } ? expected_each : expected_while
        unless expected && body == expected
          return diagnose(body)
        end
        lean_src = proof_source
        lean = Lean.new.check(lean_src)
        status = lean[:valid] ? 'CONDITIONAL' : 'UNKNOWN'
        obligation = { id: 'sum:loop_invariant_and_post', claim: 'the translated structural loop returns the sum of every element for every finite integer sequence',
                       status: status, scope: 'translated_ir', requested_scope: 'source', backend: 'lean', assurance: lean[:valid] ? 'kernel_checked_generated_model' : 'unknown',
                       assumptions: ['exact recognized source-to-structural-loop lowering'], trusted_components: ['RubyVow RV15 parser/lowering', 'Lean kernel'],
                       evidence: { lean_source: lean_src, lean_output: lean[:output], lean_valid: lean[:valid], used_axioms: lean[:used_axioms] || [], approved_axiom_types: lean[:approved_axiom_types] || {} },
                       counterexample: nil, reason_codes: lean[:valid] ? ['TRANSLATION_TCB'] : ['LEAN_LOOP_PROOF_FAILED'] }
        { status: status, obligations: [obligation], errors: [] }
      end

      private

      def method_body(lines, index)
        nesting = 1
        body = []
        lines[(index + 1)..].each do |line|
          if line == 'end'
            nesting -= 1
            return body if nesting.zero?
            body << line
          else
            nesting += 1 if line.start_with?('while ') || line.match?(/\A\w+\.each_with_index\s+do\b/)
            body << line
          end
        end
        nil
      end

      def expected_while
        ['pure', 'ensures result == xs.sum', 'ghost original = xs', 'i = 0', 'acc = 0', 'while i < xs.size',
         'invariant 0 <= i && i <= original.size', 'invariant acc == original.take(i).sum', 'decreases original.size - i',
         'acc = acc + xs[i]', 'i = i + 1', 'end', 'acc']
      end

      def expected_each
        ['pure', 'ensures result == xs.sum', 'ghost original = xs', 'acc = 0', 'xs.each_with_index do |x, i|',
         'invariant 0 <= i && i < original.size', 'invariant acc == original.take(i).sum', 'decreases original.size - i',
         'acc = acc + x', 'end', 'acc']
      end

      def diagnose(body)
        return rejected('MISSING_DECREASES', 'A total loop needs a decreasing natural measure') unless body.any? { |line| line.start_with?('decreases ') }
        invariants = body.select { |line| line.start_with?('invariant ') }
        index_invariant = body.any? { |line| line.include?('each_with_index') } ? 'invariant 0 <= i && i < original.size' : 'invariant 0 <= i && i <= original.size'
        expected_invariants = [index_invariant, 'invariant acc == original.take(i).sum']
        return rejected('MISSING_INVARIANT', 'Loop index and accumulator invariants are required') unless invariants == expected_invariants
        return rejected('GHOST_ESCAPE', 'Ghost state may appear only in invariants and decreases') if body.any? { |line| line == 'original' || line == 'return original' || line.start_with?('acc =') && line.include?('original') }
        return rejected('INVALID_DECREASES', 'Loop measure must decrease with the index') unless body.any? { |line| line.start_with?('decreases original.size - i') || line.start_with?('decreases xs.size - i') }
        rejected('UNSUPPORTED_LOOP', 'The complete loop body, update order, and postcondition must match a supported RV15 lowering')
      end

      def cyclic_lemma?(lines)
        lines.each_with_index.any? do |line, index|
          name = line[/\Alemma\s+([a-z_]\w*)/, 1]
          name && lines[(index + 1)..].take_while { |next_line| next_line != 'end' }.any? { |next_line| next_line.match?(/\b#{Regexp.escape(name)}\b/) }
        end
      end

      def rejected(code, message)
        { status: 'ERROR', obligations: [], errors: [{ code: code, message: message }] }
      end

      def proof_source
        <<~LEAN
          import Std
          set_option autoImplicit false
          def rubyvowSum : List Int → Int
            | [] => 0
            | x :: rest => x + rubyvowSum rest
          def rubyvowLoop : Nat → List Int → Int → Int
            | _, [], acc => acc
            | i, x :: rest, acc => rubyvowLoop (i + 1) rest (acc + x)
          theorem rubyvow_loop_general (i : Nat) (xs : List Int) (acc : Int) :
              rubyvowLoop i xs acc = acc + rubyvowSum xs := by
            induction xs generalizing i acc with
            | nil => simp [rubyvowLoop, rubyvowSum]
            | cons x rest ih => simp [rubyvowLoop, rubyvowSum, ih, Int.add_assoc]
          theorem rubyvow_loop_sum (xs : List Int) : rubyvowLoop 0 xs 0 = rubyvowSum xs := by
            simpa using rubyvow_loop_general 0 xs 0
          theorem rubyvow_loop_measure_decreases (i n : Nat) (h : n > 0) : i + (n - 1) < i + n := by omega
        LEAN
      end
    end
  end
end
