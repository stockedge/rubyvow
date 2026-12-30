# frozen_string_literal: true

require "json"
require "digest"
require "optparse"
require "pathname"

module RubyVow
  module Ledger
    ROOT = File.expand_path("../..", __dir__)
    PLAN = File.join(ROOT, "work", "plan.json")
    STATES = %w[TODO ACTIVE VERIFYING REVIEW DONE BLOCKED STALE].freeze

    def self.load_plan(path: PLAN, root: ROOT)
      data = JSON.parse(File.read(path))
      raise "plan schema must be 1" unless data["schema"] == 1
      raise "plan target must be full-spec" unless data["target"] == "full-spec"
      items = data.fetch("items")
      raise "items must be an array" unless items.is_a?(Array)
      refresh_stale!(items, root: root)
      validate!(items, root: root)
      [data, items]
    rescue JSON::ParserError, KeyError => e
      raise "invalid plan: #{e.message}"
    end

    def self.validate!(items, root: ROOT)
      raise "items must be an array" unless items.is_a?(Array)
      raise "plan items must be objects" unless items.all? { |item| item.is_a?(Hash) }
      ids = items.map { |x| x.fetch("id") }
      raise "duplicate plan IDs" unless ids.uniq.length == ids.length
      expected = (0..42).map { |n| format("V%02d", n) } + (1..54).map { |n| format("T%02d", n) }
      raise "plan ID inventory mismatch: missing=#{(expected - ids).join(',')} extra=#{(ids - expected).join(',')}" unless ids.sort == expected.sort
      by_id = items.to_h { |x| [x.fetch("id"), x] }
      priorities = []
      items.each do |item|
        id = item.fetch("id")
        raise "invalid ID #{id.inspect}" unless id.is_a?(String) && expected.include?(id)
        raise "invalid state for #{item['id']}" unless STATES.include?(item["state"])
        if item["state"] == "DONE"
          ev = item["evidence"]
          required_evidence = %w[path sha256 command exit_code expected_obligations observed_obligations]
          raise "#{id} DONE without evidence" unless ev.is_a?(Hash) && required_evidence.all? { |key| ev.key?(key) }
        end
        raise "#{id} missing title" if item["title"].to_s.strip.empty?
        raise "#{id} missing kind" unless %w[milestone test].include?(item["kind"])
        raise "#{id} missing requirement mapping" unless item["requirement_ids"].is_a?(Array) && !item["requirement_ids"].empty?
        raise "#{id} missing acceptance criteria" if item["acceptance_criteria"].to_s.strip.empty?
        raise "#{id} missing required evidence description" unless item["required_evidence"].is_a?(Array) && !item["required_evidence"].empty?
        raise "#{item['id']} missing command" if item["command"].to_s.empty?
        raise "#{item['id']} missing independent check" if item["independent_check"].to_s.empty?
        deps = item.fetch("depends_on", [])
        raise "dependencies must be unique strings in #{id}" unless deps.is_a?(Array) && deps.all? { |d| d.is_a?(String) } && deps.uniq.length == deps.length
        raise "self dependency in #{id}" if deps.include?(id)
        raise "unknown dependency in #{item['id']}" unless deps.all? { |d| by_id.key?(d) }
        priority = item["priority"]
        raise "invalid priority in #{id}" unless priority.is_a?(Integer) && priority >= 0
        priorities << priority
        if item["state"] == "DONE" && deps.any? { |dependency| by_id.fetch(dependency)["state"] != "DONE" }
          raise "#{id} DONE before dependencies are DONE"
        end
        if item["state"] == "DONE"
          ev = item["evidence"]
          required_evidence = %w[path sha256 command exit_code expected_obligations observed_obligations]
          raise "#{item['id']} DONE without complete evidence" unless ev.is_a?(Hash) && required_evidence.all? { |key| ev.key?(key) }
          raise "#{item['id']} evidence counts do not match" unless ev["expected_obligations"].is_a?(Integer) && ev["expected_obligations"].positive? && ev["expected_obligations"] == ev["observed_obligations"]
          raise "#{item['id']} evidence command did not succeed" unless ev["exit_code"] == 0
          evidence_path = ev["path"]
          raise "#{item['id']} evidence path must be repository-relative" unless evidence_path.is_a?(String) && !Pathname.new(evidence_path).absolute? && !Pathname.new(evidence_path).each_filename.any? { |part| part == ".." }
          path = File.expand_path(evidence_path, root)
          real_root = File.realpath(root)
          real_path = File.file?(path) ? File.realpath(path) : path
          raise "#{item['id']} evidence path escapes repository" unless real_path.start_with?(real_root + File::SEPARATOR)
          unless File.file?(path) && Digest::SHA256.file(path).hexdigest == ev["sha256"]
            item["state"] = "STALE"
            next
          end
          validate_done_approval!(item, path)
        end
      end
      raise "plan priorities must be unique" unless priorities.uniq.length == priorities.length
      visiting = {}; visited = {}
      walk = lambda do |id|
        raise "dependency cycle at #{id}" if visiting[id]
        return if visited[id]
        visiting[id] = true
        by_id[id].fetch("depends_on", []).each { |d| walk.call(d) }
        visiting.delete(id); visited[id] = true
      end
      ids.each { |id| walk.call(id) }
    end

    def self.validate_done_approval!(item, evidence_path)
      evidence = JSON.parse(File.read(evidence_path))
      review = evidence["independent_review"]
      approved = evidence["status"] == "REVIEWED_APPROVED" && evidence["approved"] == true &&
        review.is_a?(Hash) && review["status"] == "PASSED"
      raise "#{item.fetch('id')} DONE requires explicit passed independent review and approval" unless approved
      true
    rescue JSON::ParserError, Errno::ENOENT
      raise "#{item.fetch('id')} DONE requires readable reviewed evidence"
    end
    private_class_method :validate_done_approval!

    def self.refresh_stale!(items, root: ROOT)
      by_id = items.to_h { |i| [i["id"], i] }
      items.each do |item|
        next unless item["state"] == "DONE"
        ev = item["evidence"]
        next unless ev.is_a?(Hash) && ev["path"] && ev["sha256"]
        relative = ev["path"]
        unless relative.is_a?(String) && !Pathname.new(relative).absolute? && !Pathname.new(relative).each_filename.any? { |part| part == ".." }
          item["state"] = "STALE"
          next
        end
        path = File.expand_path(relative, root)
        real_root = File.realpath(root)
        unless path.start_with?(File.expand_path(root) + File::SEPARATOR) && File.file?(path) && File.realpath(path).start_with?(real_root + File::SEPARATOR)
          item["state"] = "STALE"
          next
        end
        item["state"] = "STALE" unless Digest::SHA256.file(path).hexdigest == ev["sha256"]
      end
      loop do
        stale_ids = items.select { |i| i["state"] == "STALE" }.map { |i| i["id"] }
        changed = false
        items.each do |item|
          next unless item["state"] == "DONE"
          if item.fetch("depends_on", []).any? { |d| stale_ids.include?(d) }
            item["state"] = "STALE"; changed = true
          end
        end
        break unless changed
      end
    end

    def self.validate_ledger!(items, path: File.join(ROOT, "WORK_LEDGER.md"))
      text = File.read(path)
      target = text[/^Plan target: ([^\r\n]+)$/i, 1]
      raise "work ledger target missing or mismatched" unless target == "full-spec"
      block = text[/<!-- RUBYVOW_PLAN_STATES_BEGIN -->(.*?)<!-- RUBYVOW_PLAN_STATES_END -->/m, 1]
      raise "work ledger state snapshot missing" unless block
      rows = block.scan(/^\|\s*([VT]\d{2})\s*\|\s*(#{STATES.join('|')})\s*\|\s*$/)
      ledger_states = rows.to_h
      raise "duplicate item rows in work ledger" unless ledger_states.length == rows.length
      expected_states = items.reject { |item| item["state"] == "TODO" }.to_h { |item| [item.fetch("id"), item.fetch("state")] }
      raise "work ledger state snapshot does not match plan" unless ledger_states == expected_states
      true
    end

    def self.validate_repository(root: ROOT)
      root = File.expand_path(root)
      plan_path = File.join(root, "work", "plan.json")
      traceability_path = File.join(root, "work", "spec-traceability.json")
      ledger_path = File.join(root, "WORK_LEDGER.md")
      data, items = load_plan(path: plan_path, root: root)
      validate_traceability!(items, path: traceability_path)
      validate_ledger!(items, path: ledger_path)
      { "status" => "VALID", "target" => data.fetch("target"), "items" => items.length,
        "plan_digest" => Digest::SHA256.file(plan_path).hexdigest,
        "traceability_digest" => Digest::SHA256.file(traceability_path).hexdigest,
        "ledger_digest" => Digest::SHA256.file(ledger_path).hexdigest,
        "state_counts" => STATES.to_h { |state| [state, items.count { |item| item["state"] == state }] } }
    end

    def self.validate_traceability!(items, path:)
      map = JSON.parse(File.read(path))
      raise "traceability schema must be 1" unless map["schema"] == 1
      records = map.fetch("items")
      raise "traceability items must be an array" unless records.is_a?(Array) && records.all? { |record| record.is_a?(Hash) }
      ids = records.map { |record| record.fetch("id") }
      expected = items.map { |item| item.fetch("id") }
      raise "traceability ID inventory mismatch" unless ids.uniq.length == ids.length && ids.sort == expected.sort
      by_id = records.to_h { |record| [record.fetch("id"), record] }
      fields = %w[title requirement_ids acceptance_criteria required_evidence spec_reference]
      items.each do |item|
        source = by_id.fetch(item.fetch("id"))
        fields.each do |field|
          raise "#{item['id']} plan differs from spec traceability field #{field}" unless item[field] == source[field]
        end
      end
      true
    rescue JSON::ParserError, KeyError => error
      raise "invalid spec traceability map: #{error.message}"
    end

    def self.status(argv)
      format = "text"
      OptionParser.new { |o| o.on("--format FORMAT", %w[text json]) { |v| format = v } }.parse!(argv)
      data, items = load_plan
      counts = STATES.to_h { |s| [s, items.count { |i| i["state"] == s }] }
      payload = { schema: 1, target: data.fetch("target"), counts: counts, next: choose(items)&.fetch("id", nil), items: items }
      format == "json" ? puts(JSON.generate(payload)) : puts("#{payload[:target]}: " + counts.map { |k,v| "#{k}=#{v}" }.join(" ") + " next=#{payload[:next] || 'none'}")
      0
    rescue StandardError => e
      warn("plan error: #{e.message}"); 2
    end

    def self.next_item(argv)
      target = "full-spec"; format = "text"
      OptionParser.new do |o|
        o.on("--target VERSION") { |v| target = v }
        o.on("--format FORMAT", %w[text json]) { |v| format = v }
      end.parse!(argv)
      target = "full-spec" if target == "2.0"
      data, items = load_plan
      raise "requested target #{target} does not match #{data['target']}" unless target == data["target"]
      item = choose(items)
      payload = item ? { schema: 1, target: target, item: item } : { schema: 1, target: target, item: nil }
      format == "json" ? puts(JSON.generate(payload)) : puts(item ? "#{item['id']} #{item['title']}" : "No eligible item")
      item ? 0 : 3
    rescue StandardError => e
      warn("plan error: #{e.message}"); 2
    end

    def self.choose(items)
      by_id = items.to_h { |i| [i["id"], i] }
      items.select { |i| %w[TODO STALE].include?(i["state"]) && i.fetch("depends_on", []).all? { |d| by_id[d]["state"] == "DONE" } }
        .sort_by { |i| [i.fetch("priority", 0), i["id"]] }.first
    end
  end
end
