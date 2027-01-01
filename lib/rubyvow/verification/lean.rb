# frozen_string_literal: true

require 'tempfile'
require_relative 'process_runner'

module RubyVow
  module Verification
    class Lean
      APPROVED_AXIOM_TYPES = {
        "propext" => "propext {a b : Prop} : (a ↔ b) → a = b",
        "Classical.choice" => "Classical.choice.{u} {α : Sort u} : Nonempty α → α",
        "Quot.sound" => "Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Quot.mk r a = Quot.mk r b"
      }.freeze

      def check(source, timeout_seconds: 90)
        source = source.to_s.gsub(/\r\n?/, "\n")
        inventory = theorem_inventory(source)
        return { valid: false, output: inventory.fetch(:error), failure_kind: 'rejected' } if inventory[:error]
        declarations = inventory.fetch(:names)
        return { valid: false, output: "RubyVow rejects Lean input with no auditable theorem or lemma" } if declarations.empty?
        type_checks = APPROVED_AXIOM_TYPES.keys.map { |name| "#check #{name}" }
        audit = (type_checks + declarations.map { |name| "#print axioms #{name}" }).join("\n")
        Tempfile.create(['rubyvow-', '.lean']) do |file|
          file.write(source)
          file.write("\n")
          file.write(audit)
          file.flush
          exe = ENV['RUBYVOW_LEAN'] || File.join(ENV.fetch('USERPROFILE', ''), '.elan', 'toolchains', 'leanprover--lean4---v4.37.1', 'bin', 'lean.exe')
          exe = 'lean' unless ENV.key?('RUBYVOW_LEAN') || File.file?(exe)
          result = ProcessRunner.run([exe, file.path], timeout_seconds: timeout_seconds)
          output = [result[:out], result[:err], (result[:timeout] ? 'Lean timed out' : nil)].compact.reject(&:empty?).join("\n")
          audits = declarations.map do |name|
            output.match?(/['`]?#{Regexp.escape(name)}['`]?\s+(?:does not depend on any axioms|depends on axioms:\s*\[[^\]]*\])/i)
          end
          used_axioms = output.scan(/depends on axioms:\s*\[([^\]]+)\]/i).flatten.flat_map { |s| s.split(",").map(&:strip) }.uniq
          leaked = used_axioms.reject { |axiom| APPROVED_AXIOM_TYPES.key?(axiom) }
          exact_types = APPROVED_AXIOM_TYPES.all? { |_name, type| output.include?(type) }
          memory_exhausted = output.match?(/out of memory|memory exhausted|failed to allocate|cannot allocate memory|allocation failure/i)
          valid = result[:status]&.success? && !result[:timeout] && audits.all? && exact_types && leaked.empty?
          output = "RubyVow refuses unapproved theorem axioms: #{leaked.join(', ')}\n#{output}" unless leaked.empty?
          output = "RubyVow rejects missing theorem axiom audit output\n#{output}" unless audits.all?
          output = "RubyVow rejects changed or missing approved axiom types\n#{output}" unless exact_types
          failure_kind = if result[:timeout] || memory_exhausted
                           'unavailable'
                         elsif valid
                           nil
                         else
                           'rejected'
                         end
          { valid: !!valid, output: output, failure_kind: failure_kind, used_axioms: used_axioms, approved_axiom_types: APPROVED_AXIOM_TYPES }
        end
      rescue Errno::ENOENT, Timeout::Error => e
        { valid: false, output: "Lean unavailable: #{e.message}", failure_kind: 'unavailable' }
      end

      private

      def theorem_inventory(source)
        code = mask_lean_comments_and_strings(source)
        return { names: [], error: 'RubyVow rejects Lean source that can generate declarations during elaboration' } if
          code.match?(/\b(?:macro(?:_rules)?|syntax|declare_syntax_cat|elab|run_cmd|initialize|builtin_initialize|example)\b|#eval\b/)
        import_commands = code.scan(/^\s*import\s+(.+)$/)
        return { names: [], error: 'RubyVow found a Lean import command it could not safely enumerate' } unless
          code.scan(/\bimport\b/).length == import_commands.length
        imports = import_commands.flatten.flat_map { |line| line.split(/\s+/) }
        return { names: [], error: 'RubyVow permits only the fixed Init and Std imports in Lean proof input' } if
          (imports - %w[Init Std]).any?

        namespace = []
        names = []
        pending = +''
        code.each_line do |line|
          if (match = line.match(/^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)/))
            namespace.concat(match[1].split("."))
          elsif (match = line.match(/^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*(?:--.*)?$/))
            if match[1]
              closing = match[1].split(".")
              namespace.pop(closing.length) if namespace.last(closing.length) == closing
            else
              namespace.pop unless namespace.empty?
            end
          else
            if !pending.empty?
              combined = pending + line
              declaration = /^\s*(?:(?:@\[[^\]]*\]\s*)|(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|lemma)\s+/
              if combined.match?(declaration)
                candidate = combined
                pending = +''
              elsif pending.lstrip.start_with?('@[') && !pending.include?(']')
                pending = combined
                next
              else
                pending = +''
                candidate = line
              end
            elsif line.match?(/^\s*(?:@\[|(?:private|protected|noncomputable|unsafe|partial)\s*\z)/) &&
                !line.match?(/\b(?:theorem|lemma)\b/)
              pending << line
              next
            else
              candidate = line
            end
            segment = '(?:[A-Za-z_][A-Za-z0-9_\x27]*|«[^»\n]+»)'
            declaration = /^\s*(?:(?:@\[[^\]]*\]\s*)|(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|lemma)\s+(#{segment}(?:\.#{segment})*)/
            if (match = candidate.match(declaration)) && valid_lean_qname?(match[1])
              local_name = match[1]
              names << (namespace.empty? ? local_name : (namespace + [local_name]).join("."))
            elsif candidate.match?(/^\s*(?:(?:@\[[^\]]*\]\s*)|(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|lemma)\b/)
              return { names: [], error: 'RubyVow could not safely enumerate a Lean theorem or lemma declaration' }
            end
          end
        end
        keyword_count = code.scan(/\b(?:theorem|lemma)\b/).length
        return { names: [], error: 'RubyVow found a theorem or lemma command it could not safely enumerate' } unless keyword_count == names.length
        return { names: [], error: 'RubyVow rejects duplicate theorem names that cannot be audited independently' } unless
          names.uniq.length == names.length
        { names: names.uniq, error: nil }
      end

      def valid_lean_qname?(name)
        segments = name.scan(/«[^»]*»|[^.]+/)
        return false if segments.empty? || segments.join('.') != name
        segments.all? do |segment|
          segment.match?(/\A[A-Za-z_][A-Za-z0-9_']*\z/) ||
            (segment.start_with?("\u00ab") && segment.end_with?("\u00bb") && segment.length > 2)
        end
      end

      def mask_lean_comments_and_strings(source)
        output = source.dup
        index = 0
        block_depth = 0
        in_string = false
        while index < source.length
          if in_string
            if source[index] == '\\'
              output[index] = ' '
              output[index + 1] = ' ' if index + 1 < source.length && source[index + 1] != "\n"
              index += 2
              next
            elsif source[index] == '"'
              in_string = false
            end
            output[index] = ' ' unless source[index] == "\n"
            index += 1
          elsif block_depth.positive?
            if source[index, 2] == '/-'
              block_depth += 1
              output[index, 2] = '  '
              index += 2
            elsif source[index, 2] == '-/'
              block_depth -= 1
              output[index, 2] = '  '
              index += 2
            else
              output[index] = ' ' unless source[index] == "\n"
              index += 1
            end
          elsif source[index, 2] == '/-'
            block_depth = 1
            output[index, 2] = '  '
            index += 2
          elsif source[index, 2] == '--'
            while index < source.length && source[index] != "\n"
              output[index] = ' '
              index += 1
            end
          elsif source[index] == '"'
            in_string = true
            output[index] = ' '
            index += 1
          else
            index += 1
          end
        end
        output
      end
    end
  end
end
