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
        declarations = theorem_names(source)
        return { valid: false, output: "RubyVow rejects Lean input with no auditable theorem or lemma" } if declarations.empty?
        type_checks = APPROVED_AXIOM_TYPES.keys.map { |name| "#check #{name}" }
        audit = (type_checks + declarations.map { |name| "#print axioms #{name}" }).join("\n")
        Tempfile.create(['rubyvow-', '.lean']) do |file|
          file.write(source)
          file.write("\n")
          file.write(audit)
          file.flush
          exe = ENV['RUBYVOW_LEAN'] || File.join(ENV.fetch('USERPROFILE', ''), '.elan', 'toolchains', 'leanprover--lean4---v4.37.1', 'bin', 'lean.exe')
          exe = 'lean' unless File.file?(exe)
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
        { valid: false, output: "Lean unavailable: #{e.message}" }
      end

      private

      def theorem_names(source)
        namespace = []
        names = []
        source.each_line do |line|
          if (match = line.match(/^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)/))
            namespace.concat(match[1].split("."))
          elsif (match = line.match(/^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*(?:--.*)?$/))
            if match[1]
              closing = match[1].split(".")
              namespace.pop(closing.length) if namespace.last(closing.length) == closing
            else
              namespace.pop unless namespace.empty?
            end
          elsif (match = line.match(/^\s*(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)/))
            names << (namespace.empty? ? match[1] : (namespace + match[1].split(".")).join("."))
          end
        end
        names.uniq
      end
    end
  end
end
