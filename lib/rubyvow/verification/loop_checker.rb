# frozen_string_literal: true

require 'digest'
require 'json'
require 'prism'

module RubyVow
  module Verification
    # Parses the RV15 while/each_with_index sum fragment and records a
    # source-derived structural-list lowering. The result remains conditional:
    # Prism-to-list correspondence and Ruby iteration semantics stay in the TCB.
    class LoopChecker
      def check(source)
        raw_lines = source.lines
        tokens = Prism.lex(source).value.map(&:first)
        tokens_by_line = tokens.group_by { |token| token.location.start_line }
        method_tokens = tokens.select { |token| token.type == :KEYWORD_DEF }
        return rejected('UNSUPPORTED_LOOP', 'A total sum method is required') if method_tokens.empty?
        return rejected('DUPLICATE_OR_TRAILING_CODE', 'Only one Ruby method definition is accepted in a loop source') unless method_tokens.length == 1
        header_line = method_tokens.first.location.start_line
        header_tokens = Array(tokens_by_line[header_line]).reject { |token| %i[NEWLINE IGNORED_NEWLINE COMMENT EOF].include?(token.type) }
        unless header_tokens[0]&.value == 'total' && header_tokens[1]&.type == :KEYWORD_DEF
          return rejected('UNSUPPORTED_LOOP', 'Expected a total sum method over Seq[Integer]')
        end
        lines_with_numbers = raw_lines.each_with_index.filter_map do |line, line_index|
          stripped = line.strip
          [stripped, line_index + 1] unless stripped.empty? || stripped.start_with?('#')
        end
        index = lines_with_numbers.index { |_line, line_number| line_number == header_line }
        return rejected('UNSUPPORTED_LOOP', 'Expected a total sum method over Seq[Integer]') unless index
        lines = lines_with_numbers.map(&:first)
        header = lines[index].match(/\Atotal\s+def\s+sum\s*\(\s*([a-z_]\w*)\s*:\s*Seq\s*\[\s*Integer\s*\]\s*\)\s*->\s*Integer\z/)
        return rejected('UNSUPPORTED_LOOP', 'Expected a total sum method over Seq[Integer]') unless header
        return rejected('UNAPPROVED_AXIOM', 'Loop proofs cannot introduce axioms') if lines.any? { |line| line.match?(/\Aaxiom\b/) }
        return rejected('CYCLIC_LEMMA', 'Recursive lemma dependencies are not supported') if cyclic_lemma?(lines)
        prefix = lines[0...index]
        return rejected('DUPLICATE_OR_TRAILING_CODE', 'Code before the total sum method is outside the accepted RV15 source shape') unless prefix.empty?
        body = method_body(lines_with_numbers, index, tokens_by_line)
        return rejected('UNCLOSED_METHOD', 'sum method has no closing end') unless body
        trailing = lines[(index + body.length + 2)..] || []
        return rejected('DUPLICATE_OR_TRAILING_CODE', 'Only one complete sum method is accepted') unless trailing.empty?
        loop = parse_loop(body, header[1])
        return diagnose(body, header[1]) unless loop
        if loop[:initial_acc] != 0
          value = loop[:initial_acc]
          return { status: 'REFUTED', obligations: [{ id: 'sum:loop_post', claim: 'loop accumulator starts at the empty-prefix sum', status: 'REFUTED', backend: 'independent_ir_replay', assurance: 'bounded_concrete_replay', counterexample: { sequence: [0], actual_result: value, expected_result: 0 }, reason_codes: ['LOOP_INITIAL_VALUE'] }], errors: [] }
        end
        lean_src = proof_source(loop)
        lean = Lean.new.check(lean_src)
        used_axioms = lean[:used_axioms] || []
        unapproved_axioms = used_axioms - Lean::APPROVED_AXIOM_TYPES.keys
        kernel_valid = lean[:valid] && unapproved_axioms.empty?
        status = kernel_valid ? 'CONDITIONAL' : 'UNKNOWN'
        evidence = { parsed_source: loop, lean_source: lean_src, lean_output: lean[:output], lean_valid: lean[:valid],
                     kernel_valid: kernel_valid, used_axioms: used_axioms,
                     unapproved_axioms: unapproved_axioms, approved_axiom_types: lean[:approved_axiom_types] || {},
                     source_digest: Digest::SHA256.hexdigest(source.b),
                     lowered_model: source_lowering_model(loop),
                     lowering_digest: Digest::SHA256.hexdigest(JSON.generate(source_lowering_model(loop))),
                     proof_source_digest: Digest::SHA256.hexdigest(lean_src.b) }
        obligations = loop_obligation_specs.map do |id, claim, theorem_name|
          { id: id, claim: claim, status: status, scope: 'translated_ir', requested_scope: 'source',
            backend: 'lean', assurance: kernel_valid ? 'kernel_checked_generated_model' : 'unknown',
            assumptions: source_lowering_assumptions(loop),
            trusted_components: ['RubyVow RV15 parser/lowering', 'Lean kernel'],
            evidence: evidence.merge(theorem_name: theorem_name), counterexample: nil,
            reason_codes: kernel_valid ? ['TRANSLATION_TCB'] : ['LEAN_LOOP_PROOF_FAILED'] }
        end
        { status: status, obligations: obligations, errors: [] }
      end

      private

      def parse_loop(body, parameter)
        return nil unless body[0] == 'pure' && body[1].match?(/\Aensures\s+result\s*==\s*([a-z_]\w*)\.sum\z/)
        sequence = body[1].match(/\Aensures\s+result\s*==\s*([a-z_]\w*)\.sum\z/)[1]
        return nil unless sequence == parameter
        cursor = 2
        ghost = body[cursor]&.match(/\Aghost\s+([a-z_]\w*)\s*=\s*#{Regexp.escape(sequence)}\z/)
        return nil unless ghost
        ghost_name = ghost[1]
        cursor += 1

        while_index = (cursor...body.length).find { |index| body[index].start_with?('while ') }
        each_index = (cursor...body.length).find { |index| body[index].include?('.each_with_index do') }
        if while_index && (!each_index || while_index < each_index)
          while_match = body[while_index].match(/\Awhile\s+([a-z_]\w*)\s*<\s*#{Regexp.escape(sequence)}\.size\z/)
          return nil unless while_match
          index_name = while_match[1]
          # Index and accumulator initialization can appear in either order,
          # but both must occur exactly once before the loop.
          init_lines = body[cursor...while_index]
          index_init = init_lines.find { |line| line.match?(/\A#{Regexp.escape(index_name)}\s*=\s*0\z/) }
          accumulator_init = init_lines.filter_map { |line| line.match(/\A([a-z_]\w*)\s*=\s*(-?\d+)\z/) }.find { |match| match[1] != index_name }
          return nil unless init_lines.length == 2 && index_init && accumulator_init
          accumulator_name = accumulator_init[1]
          return parse_while_loop(body, while_index, sequence, ghost_name, index_name, accumulator_name,
            Integer(accumulator_init[2], 10))
        end

        each_index ||= (cursor...body.length).find { |index| body[index].include?('.each_with_index do') }
        return nil unless each_index == cursor + 1
        accumulator_init = body[cursor]&.match(/\A([a-z_]\w*)\s*=\s*(-?\d+)\z/)
        return nil unless accumulator_init
        accumulator_name = accumulator_init[1]
        iterator = body[each_index]&.match(/\A#{Regexp.escape(sequence)}\.each_with_index\s+do\s+\|\s*([a-z_]\w*)\s*,\s*([a-z_]\w*)\s*\|\z/)
        return nil unless iterator
        parse_each_loop(body, each_index, sequence, ghost_name, accumulator_name,
          Integer(accumulator_init[2], 10), iterator[1], iterator[2])
      end

      def parse_while_loop(body, cursor, sequence, ghost, index, accumulator, initial_acc)
        return nil unless [sequence, ghost, index, accumulator].uniq.length == 4
        loop_end = matching_loop_end(body, cursor)
        return nil unless loop_end
        loop_lines = body[(cursor + 1)...loop_end]
        invariants = loop_lines.select { |line| line.start_with?('invariant ') }
        measures = loop_lines.select { |line| line.start_with?('decreases ') }
        measure = measures.first
        executable = loop_lines.reject { |line| line.start_with?('invariant ', 'decreases ') }
        expected_index = "invariant 0 <= #{index} && #{index} <= #{ghost}.size"
        expected_accumulator = "invariant #{accumulator} == #{ghost}.take(#{index}).sum"
        update = executable[0] && normalize(executable[0])
        increment = executable[1] && normalize(executable[1])
        expected_update = ["#{accumulator}=#{accumulator}+#{sequence}[#{index}]", "#{accumulator}+=#{sequence}[#{index}]",
          "#{accumulator}=#{sequence}[#{index}]+#{accumulator}"]
        expected_increment = ["#{index}=#{index}+1", "#{index}+=1"]
        return nil unless measures.length == 1
        expected = [normalize(expected_index), normalize(expected_accumulator)]
        actual = invariants.map { |line| normalize(line) }
        return nil unless actual.length == expected.length && actual.uniq.length == expected.length && actual.sort == expected.sort
        return nil unless measure && normalize(measure.delete_prefix('decreases ')) == "#{ghost}.size-#{index}"
        return nil unless expected_update.include?(update) && expected_increment.include?(increment)
        return nil unless body[(loop_end + 1)..] == [accumulator]
        { kind: :while, sequence: sequence, ghost: ghost, index: index, accumulator: accumulator,
          initial_acc: initial_acc, invariants: invariants, measure: measure,
          updates: executable, loop_span: [cursor + 1, loop_end + 1] }
      end

      def parse_each_loop(body, cursor, sequence, ghost, accumulator, initial_acc, item, index)
        return nil unless [sequence, ghost, index, accumulator, item].uniq.length == 5
        loop_end = matching_loop_end(body, cursor)
        return nil unless loop_end
        loop_lines = body[(cursor + 1)...loop_end]
        invariants = loop_lines.select { |line| line.start_with?('invariant ') }
        measures = loop_lines.select { |line| line.start_with?('decreases ') }
        measure = measures.first
        executable = loop_lines.reject { |line| line.start_with?('invariant ', 'decreases ') }
        expected_index = "invariant 0 <= #{index} && #{index} < #{ghost}.size"
        expected_accumulator = "invariant #{accumulator} == #{ghost}.take(#{index}).sum"
        update = executable[0] && normalize(executable[0])
        expected_update = ["#{accumulator}=#{accumulator}+#{item}", "#{accumulator}+=#{item}", "#{accumulator}=#{item}+#{accumulator}"]
        return nil unless measures.length == 1
        expected = [normalize(expected_index), normalize(expected_accumulator)]
        actual = invariants.map { |line| normalize(line) }
        return nil unless actual.length == expected.length && actual.uniq.length == expected.length && actual.sort == expected.sort
        return nil unless measure && normalize(measure.delete_prefix('decreases ')) == "#{ghost}.size-#{index}"
        return nil unless executable.length == 1 && expected_update.include?(update)
        return nil unless body[(loop_end + 1)..] == [accumulator]
        { kind: :each, sequence: sequence, ghost: ghost, index: index, item: item, accumulator: accumulator,
          initial_acc: initial_acc, invariants: invariants, measure: measure,
          updates: executable, loop_span: [cursor + 1, loop_end + 1] }
      end

      def matching_loop_end(body, start_index)
        nesting = 1
        (start_index + 1...body.length).each do |index|
          line = body[index]
          nesting += 1 if line.match?(/\A(?:while|if|unless|case|begin|for)\b/) ||
            line.match?(/\A\w+\.each_with_index\s+do\b/) || line.match?(/\bdo\s*(?:\|.*\|)?\z/)
          if line == 'end'
            nesting -= 1
            return index if nesting.zero?
          end
        end
        nil
      end

      def normalize(text)
        text.gsub(/\s+/, '')
      end

      def loop_obligation_specs
        [
          ['sum:loop_invariant_init', 'the loop index and accumulator invariants hold initially', 'rubyvow_loop_invariant_initial'],
          ['sum:loop_invariant_step', 'the source loop update preserves the prefix-sum accumulator and index invariant', 'rubyvow_source_body_step'],
          ['sum:loop_exit_post', 'loop exit establishes the full-sequence sum postcondition', 'rubyvow_loop_exit_full_prefix'],
          ['sum:loop_index_safety', 'the current index is within the sequence before element access', 'rubyvow_loop_index_safe'],
          ['sum:loop_total_decrease', 'the natural loop measure decreases on every iteration', 'rubyvow_loop_measure_decreases']
        ]
      end

      def source_lowering_assumptions(loop)
        assumptions = ['recognized source-to-structural-loop lowering',
          'source accumulator/index updates correspond to the generated list transition']
        assumptions << 'each_with_index yields the immutable sequence element at its yielded index' if loop.fetch(:kind) == :each
        assumptions
      end

      def source_lowering_model(loop)
        {
          kind: loop.fetch(:kind), sequence: loop.fetch(:sequence), ghost: loop.fetch(:ghost),
          index: loop.fetch(:index), accumulator: loop.fetch(:accumulator),
          item: loop[:item], initial_accumulator: loop.fetch(:initial_acc),
          update_order: normalize(loop.fetch(:updates).first).include?("#{loop.fetch(:accumulator)}+") ? :right : :left,
          invariants: loop.fetch(:invariants).map { |line| normalize(line) }.sort,
          decreases: normalize(loop.fetch(:measure).delete_prefix('decreases ')),
          updates: loop.fetch(:updates).map { |line| normalize(line) },
          loop_span: loop.fetch(:loop_span)
        }
      end

      def method_body(lines, index, tokens_by_line)
        nesting = 1
        body = []
        lines[(index + 1)..].each do |line, line_number|
          tokens = Array(tokens_by_line[line_number])
          if line == 'end' && tokens.any? { |token| token.type == :KEYWORD_END }
            nesting -= 1
            return body if nesting.zero?
            body << line
          else
            nesting += 1 if line.match?(/\A(?:while|if|unless|case|begin|for)\b/) ||
              line.match?(/\A\w+\.each_with_index\s+do\b/) || tokens.any? { |token| token.type == :KEYWORD_DO }
            body << line
          end
        end
        nil
      end

      def diagnose(body, parameter)
        return rejected('MISSING_DECREASES', 'A total loop needs a decreasing natural measure') unless body.any? { |line| line.start_with?('decreases ') }
        ghost_declaration = body.each_with_index.filter_map do |line, index|
          match = line.match(/\Aghost\s+([a-z_]\w*)\s*=\s*([a-z_]\w*)\z/)
          [match[1], index] if match
        end.first
        ghost_name, ghost_position = ghost_declaration
        first_ghost_use = ghost_name && body.index do |line|
          line.match?(/\b#{Regexp.escape(ghost_name)}\b/) && !line.start_with?('ghost ')
        end
        return rejected('GHOST_BEFORE_READ', 'Ghost assignment must precede every invariant or measure read') if first_ghost_use && (!ghost_position || ghost_position > first_ghost_use)
        invariants = body.select { |line| line.start_with?('invariant ') }
        each = body.find { |line| line.include?('.each_with_index do') }
        iterator = each&.match(/\A#{Regexp.escape(parameter)}\.each_with_index\s+do\s+\|\s*[a-z_]\w*\s*,\s*([a-z_]\w*)\s*\|\z/)
        while_header = body.find { |line| line.start_with?('while ') }
        while_match = while_header&.match(/\Awhile\s+([a-z_]\w*)/)
        index_name = iterator ? iterator[1] : while_match&.[](1)
        accumulator_init = body.filter_map { |line| line.match(/\A([a-z_]\w*)\s*=\s*-?\d+\z/) }.find { |m| m[1] != index_name }
        accumulator_name = accumulator_init&.[](1)
        return rejected('MISSING_INVARIANT', 'Loop index and accumulator invariants are required') unless ghost_name && index_name && accumulator_name
        index_bound = each ? '<' : '<='
        expected_invariants = ["invariant 0 <= #{index_name} && #{index_name} #{index_bound} #{ghost_name}.size",
                              "invariant #{accumulator_name} == #{ghost_name}.take(#{index_name}).sum"]
        return rejected('MISSING_INVARIANT', 'Loop index and accumulator invariants are required') unless invariants == expected_invariants
        loop_start = body.index { |line| line.start_with?('while ') || line.include?('.each_with_index do') }
        loop_end = loop_start && matching_loop_end(body, loop_start)
        if ghost_name && loop_start && loop_end
          return rejected('GHOST_ESCAPE', 'Ghost state may appear only in invariants and decreases') if body[loop_start].match?(/\b#{Regexp.escape(ghost_name)}\b/)
          runtime_loop = body[(loop_start + 1)...loop_end].reject { |line| line.start_with?('invariant ', 'decreases ') }
          tail = body[(loop_end + 1)..] || []
          return rejected('GHOST_ESCAPE', 'Ghost state may appear only in invariants and decreases') if (runtime_loop + tail).any? { |line| line.match?(/\b#{Regexp.escape(ghost_name)}\b/) }
        end
        expected_measure = ghost_name && index_name ? "decreases #{ghost_name}.size - #{index_name}" : nil
        return rejected('INVALID_DECREASES', 'Loop measure must decrease with the index') unless expected_measure && body.include?(expected_measure)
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

      def proof_source(loop)
        source_model = source_lowering_model(loop)
        source_step_calculation = if source_model.fetch(:update_order) == :left
                                   <<~LEAN.chomp
                                     calc
                                       item + acc = xs[index]'hindex + rubyvowSum (xs.take index) := by rw [hitem, hacc]
                                       _ = rubyvowSum (xs.take index) + xs[index]'hindex := Int.add_comm _ _
                                       _ = rubyvowSum (xs.take index ++ [xs[index]'hindex]) := by rw [rubyvow_sum_append_one]
                                       _ = rubyvowSum (xs.take (index + 1)) := by rw [← rubyvow_list_take_step xs index hindex]
                                   LEAN
                                 else
                                   <<~LEAN.chomp
                                     calc
                                       acc + item = rubyvowSum (xs.take index) + xs[index]'hindex := by rw [hacc, hitem]
                                       _ = rubyvowSum (xs.take index ++ [xs[index]'hindex]) := by rw [rubyvow_sum_append_one]
                                       _ = rubyvowSum (xs.take (index + 1)) := by rw [← rubyvow_list_take_step xs index hindex]
                                   LEAN
                                 end
        <<~LEAN
          import Std
          set_option autoImplicit false
          def rubyvowSourceLoopKind : String := "#{source_model.fetch(:kind)}"
          def rubyvowSourceSequenceName : String := "#{source_model.fetch(:sequence)}"
          def rubyvowSourceGhostName : String := "#{source_model.fetch(:ghost)}"
          def rubyvowSourceIndexName : String := "#{source_model.fetch(:index)}"
          def rubyvowSourceAccumulatorName : String := "#{source_model.fetch(:accumulator)}"
          def rubyvowSourceItemName : String := "#{source_model[:item]}"
          def rubyvowSourceInvariants : List String := [#{source_model.fetch(:invariants).map { |item| lean_string(item) }.join(', ')}]
          def rubyvowSourceDecreases : String := #{lean_string(source_model.fetch(:decreases))}
          def rubyvowSourceUpdates : List String := [#{source_model.fetch(:updates).map { |item| lean_string(item) }.join(', ')}]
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
          theorem rubyvow_loop_invariant_initial (xs : List Int) :
              (0 : Nat) ≤ xs.length ∧ (0 : Int) = rubyvowSum ([] : List Int) := by
            simp [rubyvowSum]
          theorem rubyvow_loop_exit_full_prefix (xs : List Int) (acc : Int)
              (hacc : acc = rubyvowSum (xs.take xs.length)) : acc = rubyvowSum xs := by
            simpa using hacc
          theorem rubyvow_loop_index_safe (index size : Nat)
              (hbound : index ≤ size) (hguard : index < size) : index < size := by omega
          theorem rubyvow_sum_append_one (preList : List Int) (x : Int) :
              rubyvowSum (preList ++ [x]) = rubyvowSum preList + x := by
            induction preList with
            | nil => simp [rubyvowSum]
            | cons head tail ih => simp [rubyvowSum, ih, Int.add_assoc]
          theorem rubyvow_list_take_step (xs : List Int) (index : Nat) (hindex : index < xs.length) :
              xs.take (index + 1) = xs.take index ++ [xs[index]'hindex] := by
            induction xs generalizing index with
            | nil => simp at hindex
            | cons x xs ih =>
              cases index with
              | zero => simp
              | succ index =>
                have htail : index < xs.length := by simpa using hindex
                have hpositive : 0 < index + 1 := by omega
                rw [show index + 1 + 1 = (index + 1) + 1 by omega]
                rw [List.take_succ_cons]
                rw [List.take_cons hpositive]
                rw [List.getElem_cons_succ]
                rw [ih index htail]
                simp
          theorem rubyvow_source_body_step (xs : List Int) (index : Nat) (acc item : Int)
              (hindex : index < xs.length)
              (hacc : acc = rubyvowSum (xs.take index))
              (hitem : item = xs[index]'hindex) :
              #{source_model.fetch(:update_order) == :left ? 'item + acc' : 'acc + item'} =
                  rubyvowSum (xs.take (index + 1)) ∧ index + 1 ≤ xs.length := by
            constructor
            · #{source_step_calculation.gsub("\n", "\n  ")}
            · omega
          theorem rubyvow_index_invariant_step (preList : List Int) (x : Int) :
              (preList ++ [x]).length = preList.length + 1 := by simp
          theorem rubyvow_loop_measure_decreases (size index : Nat) (hindex : index < size) :
              size - (index + 1) < size - index := by omega
        LEAN
      end

      def lean_string(value)
        escaped = value.each_char.map do |character|
          case character
          when '"' then '\\"'
          when '\\' then '\\\\'
          else character
          end
        end.join
        "\"#{escaped}\""
      end
    end
  end
end
