# frozen_string_literal: true

require "json"
root = File.expand_path("..", __dir__)
plan_path = File.join(__dir__, "plan.json")
previous = begin
  JSON.parse(File.read(plan_path))["items"].to_h { |item| [item["id"], item] }
rescue Errno::ENOENT, JSON::ParserError, KeyError
  {}
end
vdeps = {
  "V01" => %w[V00], "V02" => %w[V01], "V03" => %w[V02], "V04" => %w[V03 V37],
  "V05" => %w[V04], "V06" => %w[V05], "V07" => %w[V06], "V08" => %w[V07 V38],
  "V09" => %w[V08], "V10" => %w[V09], "V11" => %w[V10 V39 V40], "V12" => %w[V11 V41],
  "V13" => %w[V03], "V14" => %w[V13], "V15" => %w[V14], "V16" => %w[V15],
  "V17" => %w[V16], "V18" => %w[V17], "V19" => %w[V18], "V20" => %w[V19],
  "V21" => %w[V20], "V22" => %w[V21], "V23" => %w[V22], "V24" => %w[V23],
  "V25" => %w[V24], "V26" => %w[V25], "V27" => %w[V26], "V28" => %w[V27 V42],
  "V29" => %w[V27], "V30" => %w[V29], "V31" => %w[V30], "V32" => %w[V31],
  "V33" => %w[V32], "V34" => %w[V33], "V35" => %w[V34], "V36" => %w[V35],
  "V37" => %w[V03], "V38" => %w[V02 V37], "V39" => %w[V04],
  "V40" => %w[V08 V38], "V41" => %w[V11 V39 V40], "V42" => %w[V23 V36 V37 V38 V39 V40 V41]
}
items = (0..42).map do |n|
  id = format("V%02d", n)
  { "id" => id, "title" => "Verification milestone #{id}", "kind" => "milestone", "state" => "TODO", "priority" => n,
    "depends_on" => vdeps.fetch(id, n.zero? ? [] : [format("V%02d", n - 1)]),
    "command" => "bin/acceptance --suite #{id.downcase} --target full-spec", "independent_check" => "Independent review of #{id} artifacts and obligations", "evidence" => nil }
end
items.concat((1..54).map do |n|
  id = format("T%02d", n)
  v = n <= 24 ? format("V%02d", [[n / 2, 1].max, 24].min) : format("V%02d", [n - 12, 42].min)
  { "id" => id, "title" => "Conformance test #{id}", "kind" => "test", "state" => "TODO", "priority" => 100 + n,
    "depends_on" => [v], "command" => "bin/acceptance --suite #{id.downcase} --target full-spec", "independent_check" => "Independent oracle and reason-specific negative result for #{id}", "evidence" => nil }
end)
items.each do |item|
  old = previous[item["id"]]
  next unless old
  item["state"] = old["state"] if old["state"]
  item["evidence"] = old["evidence"] if old.key?("evidence")
end
File.write(plan_path, JSON.pretty_generate({ "schema" => 1, "target" => "full-spec", "language_spec" => "2.0 revision 3", "items" => items }) + "\n")
