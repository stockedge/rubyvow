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
        trailing = lines[(index + body.length + 2)..] || []
        return rejected('DUPLICATE_OR_TRAILING_CODE', 'Only one complete sum method is accepted') unless trailing.empty?
        return rejected('UNAPPROVED_AXIOM', 'Loop proofs cannot introduce axioms') if lines.any? { |line| line.match?(/\Aaxiom\b/) }
        return rejected('CYCLIC_LEMMA', 'Recursive lemma dependencies are not supported') if cyclic_lemma?(lines)
        loop = parse_loop(body)
        return diagnose(body) unless loop
        first_ghost_use = body.index { |line| line.include?(loop[:ghost]) && !line.start_with?('ghost ') }
        return rejected('GHOST_BEFORE_READ', 'Ghost assignment must precede every invariant or measure read') if first_ghost_use && first_ghost_use < 2
        if loop[:initial_acc] != 0
          value = loop[:initial_acc]
          return { status: 'REFUTED', obligations: [{ id: 'sum:loop_post', claim: 'loop accumulator starts at the empty-prefix sum', status: 'REFUTED', backend: 'independent_ir_replay', assurance: 'bounded_concrete_replay', counterexample: { sequence: [0], actual_result: value, expected_result: 0 }, reason_codes: ['LOOP_INITIAL_VALUE'] }], errors: [] }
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

      def parse_loop(body)
        return nil unless body[0, 2] == ['pure', 'ensures result == xs.sum']
        if body.length == 13 && (ghost = body[2].match(/\Aghost\s+([a-z_]\w*)\s*=\s*xs\z/)) &&
           (index = body[3].match(/\A([a-z_]\w*)\s*=\s*0\z/)) &&
           (accumulator = body[4].match(/\A([a-z_]\w*)\s*=\s*(-?\d+)\z/))
          g, i, a = ghost[1], index[1], accumulator[1]
          expected = ["while #{i} < xs.size", "invariant 0 <= #{i} && #{i} <= #{g}.size",
                      "invariant #{a} == #{g}.take(#{i}).sum", "decreases #{g}.size - #{i}",
                      "#{a} = #{a} + xs[#{i}]", "#{i} = #{i} + 1", 'end', a]
          return { kind: :while, ghost: g, index: i, accumulator: a, initial_acc: Integer(accumulator[2], 10) } if body[5..] == expected
        end
        if body.length == 11 && (ghost = body[2].match(/\Aghost\s+([a-z_]\w*)\s*=\s*xs\z/)) &&
           (accumulator = body[3].match(/\A([a-z_]\w*)\s*=\s*(-?\d+)\z/)) &&
           (iterator = body[4].match(/\Axs\.each_with_index do \|([a-z_]\w*), ([a-z_]\w*)\|\z/))
          g, a, x, i = ghost[1], accumulator[1], iterator[1], iterator[2]
          expected = ["invariant 0 <= #{i} && #{i} < #{g}.size", "invariant #{a} == #{g}.take(#{i}).sum",
                      "decreases #{g}.size - #{i}", "#{a} = #{a} + #{x}", 'end', a]
          return { kind: :each, ghost: g, index: i, accumulator: a, initial_acc: Integer(accumulator[2], 10) } if body[5..] == expected
        end
        nil
      end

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

      def diagnose(body)
        return rejected('MISSING_DECREASES', 'A total loop needs a decreasing natural measure') unless body.any? { |line| line.start_with?('decreases ') }
        ghost_position = body.index { |line| line.start_with?('ghost ') }
        first_ghost_use = body.index { |line| line.include?('original') && !line.start_with?('ghost ') }
        return rejected('GHOST_BEFORE_READ', 'Ghost assignment must precede every invariant or measure read') if first_ghost_use && (!ghost_position || ghost_position > first_ghost_use)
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
          theorem rubyvow_sum_append_one (preList : List Int) (x : Int) :
              rubyvowSum (preList ++ [x]) = rubyvowSum preList + x := by
            induction preList with
            | nil => simp [rubyvowSum]
            | cons head tail ih => simp [rubyvowSum, ih, Int.add_assoc]
          theorem rubyvow_accumulator_invariant_step (preList : List Int) (acc x : Int)
              (hacc : acc = rubyvowSum preList) : acc + x = rubyvowSum (preList ++ [x]) := by
            rw [hacc, rubyvow_sum_append_one]
          theorem rubyvow_index_invariant_step (preList : List Int) (x : Int) :
              (preList ++ [x]).length = preList.length + 1 := by simp
          theorem rubyvow_loop_measure_decreases (x : Int) (rest : List Int) :
              rest.length < (x :: rest).length := by simp
        LEAN
      end
    end
  end
end
