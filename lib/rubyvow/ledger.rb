# frozen_string_literal: true

require "json"
require "digest"
require "optparse"

module RubyVow
  module Ledger
    ROOT = File.expand_path("../..", __dir__)
    PLAN = File.join(ROOT, "work", "plan.json")
    STATES = %w[TODO ACTIVE VERIFYING REVIEW DONE BLOCKED STALE].freeze

    def self.load_plan
      data = JSON.parse(File.read(PLAN))
      raise "plan schema must be 1" unless data["schema"] == 1
      items = data.fetch("items")
      raise "items must be an array" unless items.is_a?(Array)
      refresh_stale!(items)
      validate!(items)
      [data, items]
    rescue JSON::ParserError, KeyError => e
      raise "invalid plan: #{e.message}"
    end

    def self.validate!(items)
      ids = items.map { |x| x.fetch("id") }
      raise "duplicate plan IDs" unless ids.uniq.length == ids.length
      v = ids.grep(/\AV\d{2}\z/).sort
      t = ids.grep(/\AT\d{2}\z/).sort
      raise "V00-V42 plan has gaps" unless v == (0..42).map { |n| format("V%02d", n) }
      raise "T01-T54 plan has gaps" unless t == (1..54).map { |n| format("T%02d", n) }
      by_id = items.to_h { |x| [x.fetch("id"), x] }
      items.each do |item|
        raise "invalid state for #{item['id']}" unless STATES.include?(item["state"])
        raise "#{item['id']} missing command" if item["command"].to_s.empty?
        raise "#{item['id']} missing independent check" if item["independent_check"].to_s.empty?
        deps = item.fetch("depends_on", [])
        raise "unknown dependency in #{item['id']}" unless deps.all? { |d| by_id.key?(d) }
        if item["state"] == "DONE"
          ev = item["evidence"]
          raise "#{item['id']} DONE without evidence" unless ev.is_a?(Hash) && ev["path"] && ev["sha256"] && ev["command"] && ev["exit_code"] == 0 && ev["expected_obligations"] == ev["observed_obligations"]
          path = File.expand_path(ev["path"], ROOT)
          item["state"] = "STALE" unless File.file?(path) && Digest::SHA256.file(path).hexdigest == ev["sha256"]
        end
      end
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

    def self.refresh_stale!(items)
      by_id = items.to_h { |i| [i["id"], i] }
      items.each do |item|
        next unless item["state"] == "DONE"
        ev = item["evidence"]
        next unless ev.is_a?(Hash) && ev["path"] && ev["sha256"]
        path = File.expand_path(ev["path"], ROOT)
        item["state"] = "STALE" unless File.file?(path) && Digest::SHA256.file(path).hexdigest == ev["sha256"]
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
