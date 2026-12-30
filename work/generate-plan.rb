# frozen_string_literal: true

require "json"
root = File.expand_path("..", __dir__)
plan_path = File.join(__dir__, "plan.json")
previous = begin
  JSON.parse(File.read(plan_path))["items"].to_h { |item| [item["id"], item] }
rescue Errno::ENOENT, JSON::ParserError, KeyError
  {}
end
traceability = JSON.parse(File.read(File.join(__dir__, "spec-traceability.json"))).fetch("items").to_h { |item| [item.fetch("id"), item] }
vdeps = {
  "V01" => %w[V00], "V02" => %w[V01], "V03" => %w[V02], "V04" => %w[V03 V37],
  "V05" => %w[V04 V34], "V06" => %w[V05], "V07" => %w[V06], "V08" => %w[V07 V38],
  "V09" => %w[V08], "V10" => %w[V09], "V11" => %w[V10 V39 V40], "V12" => %w[V11 V41],
  "V13" => %w[V03], "V14" => %w[V13], "V15" => %w[V14], "V16" => %w[V15],
  "V17" => %w[V16], "V18" => %w[V17], "V19" => %w[V18], "V20" => %w[V19],
  "V21" => %w[V20], "V22" => %w[V21], "V23" => %w[V22], "V24" => %w[V23],
  "V25" => %w[V24], "V26" => %w[V25], "V27" => %w[V26], "V28" => %w[V27 V42],
  "V29" => %w[V06 V30], "V30" => %w[V17], "V31" => %w[V13 V06 V30],
  "V32" => %w[V22 V29 V30], "V33" => %w[V20 V32], "V34" => %w[V04],
  "V35" => %w[V15 V17 V23], "V36" => %w[V08 V11 V23 V25 V27 V34 V35],
  "V37" => %w[V03], "V38" => %w[V02 V37], "V39" => %w[V04],
  "V40" => %w[V08 V38], "V41" => %w[V11 V39 V40], "V42" => %w[V23 V36 V37 V38 V39 V40 V41]
}
test_vdeps = {
  "T01" => "V01", "T02" => "V02", "T03" => "V04", "T04" => "V04", "T05" => "V04",
  "T06" => "V05", "T07" => "V05", "T08" => "V05", "T09" => "V06", "T10" => "V06",
  "T11" => "V07", "T12" => "V07", "T13" => "V07", "T14" => "V07", "T15" => "V09",
  "T16" => "V10", "T17" => "V10", "T18" => "V11", "T19" => "V08", "T20" => "V11",
  "T21" => "V07", "T22" => "V03", "T23" => "V02", "T24" => "V05"
}
items = (0..42).map do |n|
  id = format("V%02d", n)
  spec = traceability.fetch(id)
  { "id" => id, "title" => spec.fetch("title"), "kind" => "milestone", "state" => "TODO", "priority" => n,
    "depends_on" => vdeps.fetch(id, n.zero? ? [] : [format("V%02d", n - 1)]),
    "command" => (id == "V00" ? "bin/bootstrap --profile full --format json" : (id == "V01" ? "ruby work/collect-evidence.rb --capture V01" : "bin/acceptance --suite #{id.downcase} --target full-spec")), "independent_check" => "Independent review against #{spec.fetch('spec_reference')} requirements: #{spec.fetch('requirement_ids').join(', ')}",
    "requirement_ids" => spec.fetch("requirement_ids"), "acceptance_criteria" => spec.fetch("acceptance_criteria"),
    "required_evidence" => spec.fetch("required_evidence"), "spec_reference" => spec.fetch("spec_reference"), "evidence" => nil }
end
items.concat((1..54).map do |n|
  id = format("T%02d", n)
  spec = traceability.fetch(id)
  v = test_vdeps.fetch(id) { format("V%02d", [n - 12, 42].min) }
  { "id" => id, "title" => spec.fetch("title"), "kind" => "test", "state" => "TODO", "priority" => 100 + n,
    "depends_on" => [v], "command" => "bin/acceptance --suite #{id.downcase} --target full-spec", "independent_check" => "Independent oracle and reason-specific negative result for #{id}", "evidence" => nil }
    .merge("requirement_ids" => spec.fetch("requirement_ids"), "acceptance_criteria" => spec.fetch("acceptance_criteria"),
      "required_evidence" => spec.fetch("required_evidence"), "spec_reference" => spec.fetch("spec_reference"))
end)
items.each do |item|
  old = previous[item["id"]]
  next unless old
  item["state"] = old["state"] if old["state"]
  item["evidence"] = old["evidence"] if old.key?("evidence")
end
File.write(plan_path, JSON.pretty_generate({ "schema" => 1, "target" => "full-spec", "language_spec" => "2.0 revision 3",
  "traceability_source" => "work/spec-traceability.json", "items" => items }) + "\n")
ledger_path = File.join(root, "WORK_LEDGER.md")
ledger = File.read(ledger_path)
begin_marker = "<!-- RUBYVOW_PLAN_STATES_BEGIN -->"
end_marker = "<!-- RUBYVOW_PLAN_STATES_END -->"
states = items.reject { |item| item.fetch("state") == "TODO" }.sort_by { |item| item.fetch("id") }
state_block = [begin_marker, "Plan target: full-spec", "", "| ID | State |", "|---|---|"]
state_block.concat(states.map { |item| "| #{item.fetch('id')} | #{item.fetch('state')} |" })
state_block << end_marker
state_block = state_block.join("\n")
if ledger.include?(begin_marker) && ledger.include?(end_marker)
  ledger.sub!(/#{Regexp.escape(begin_marker)}.*?#{Regexp.escape(end_marker)}/m, state_block)
else
  raise "WORK_LEDGER.md has no plan state snapshot markers"
end
File.write(ledger_path, ledger)
