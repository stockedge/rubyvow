# frozen_string_literal: true

require "minitest/autorun"
require "pathname"

class TraceabilityDocumentTest < Minitest::Test
  DOC = File.expand_path("../docs/traceability.md", __dir__)
  V_OVERRIDES = {
    4 => %w[V04 V05], 5 => %w[V06], 6 => %w[V07], 7 => %w[V07],
    8 => %w[V04 V08 V37], 9 => %w[V09 V10], 10 => %w[V04 V11 V36],
    12 => %w[V11 V27 V28 V41]
  }.freeze
  T_OVERRIDES = {
    1 => %w[T01 T02], 2 => %w[T02 T23], 3 => %w[T03 T13 T22],
    4 => %w[T03 T04 T05 T06 T07 T08 T24], 5 => %w[T09 T10],
    6 => %w[T11 T12 T13], 7 => %w[T14], 8 => %w[T03 T19 T21 T49],
    9 => %w[T15 T16 T17], 10 => %w[T19 T20 T48], 11 => %w[T18 T20],
    12 => %w[T20 T39 T40 T53]
  }.freeze

  def test_all_rv_rows_match_the_spec_work_test_mapping_and_existing_sources
    section = File.read(DOC).split("## Full specification-to-work crosswalk (RV01–RV42)", 2).fetch(1)
    table = section.split("### Crosswalk validation", 2).first
    rows = table.lines.filter_map do |line|
      next unless line.start_with?("| RV")
      columns = line.split("|").map(&:strip)
      [columns.fetch(1)[/RV\d{2}/], columns.fetch(2), columns.fetch(3), columns.fetch(4), columns.fetch(5), columns.fetch(6)]
    end

    assert_equal (1..42).map { |id| format("RV%02d", id) }, rows.map(&:first)
    expected_v = (1..42).reject { |id| id == 12 }.map { |id| format("V%02d", id) }
    assert_equal expected_v, rows.flat_map { |row| expand_ids(row[1], "V") }.uniq.sort
    assert_equal (1..54).map { |id| format("T%02d", id) }, rows.flat_map { |row| expand_ids(row[1], "T") }.uniq.sort
    rows.each do |requirement, mapping, implementations, positive, negative, maturity|
      number = requirement.delete_prefix("RV").to_i
      expected_v = V_OVERRIDES.fetch(number, [format("V%02d", number)])
      default_t = format("T%02d", number <= 12 ? number : number + 12)
      expected_t = T_OVERRIDES.fetch(number, [default_t])
      assert_equal expected_v, expand_ids(mapping, "V"), "#{requirement} V mapping"
      assert_equal expected_t, expand_ids(mapping, "T"), "#{requirement} T mapping"
      assert_match(/\A(?:Partial|Unverified)\./, maturity, "#{requirement} maturity must not imply acceptance")
      [implementations, positive, negative].each do |cell|
        links = cell.scan(/\]\(([^)]+)\)/).flatten
        refute_empty links, "#{requirement} must name source paths"
        links.each do |relative|
          refute Pathname.new(relative).absolute?, "#{requirement} contains an absolute path"
          target = File.expand_path(relative, File.dirname(DOC))
          assert File.file?(target) || File.directory?(target), "#{requirement} missing path #{relative}"
        end
      end
    end
    assert_includes section, "V00"
    assert_includes section, "V12"
    assert_includes section, "V28"
  end

  private

  def expand_ids(text, prefix)
    text.scan(/#{prefix}(\d{2})(?:–#{prefix}(\d{2}))?/).flat_map do |first, last|
      last ? (first.to_i..last.to_i).map { |id| format("#{prefix}%02d", id) } : ["#{prefix}#{first}"]
    end.uniq
  end
end
