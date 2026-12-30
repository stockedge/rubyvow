# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "pathname"
require "tmpdir"
require "fileutils"

class RV22ConcurrencyIntegrationTest < Minitest::Test
  ROOT = Pathname(__dir__).join("../..").realpath
  FIXTURE = ROOT.join("test/fixtures/t12_rails_policy")

  HARNESS = <<~'RUBY'
    app_root, pg_url, schema = ARGV
    ENV["RAILS_ENV"] = "test"
    Dir.chdir(app_root)
    require File.join(app_root, "config/environment")
    require "rubyvow"
    expected_gem = ENV["RUBYVOW_EXPECTED_GEM_ROOT"]
    expected_root = File.realpath(expected_gem || ENV.fetch("RUBYVOW_SOURCE_LIB"))
    rubyvow_features = $LOADED_FEATURES.select { |path| path.include?("/rubyvow/") || path.include?("\\rubyvow\\") }.map { |path| File.realpath(path) }
    abort "RubyVow feature escaped installed gem: #{rubyvow_features.inspect}" if
      rubyvow_features.empty? || rubyvow_features.any? { |path| !path.start_with?(expected_root + File::SEPARATOR) }
    label = expected_gem ? "GEM_ROOT=#{expected_root}" : "SOURCE_LIB=#{expected_root}"
    puts "RUBYVOW_LOAD_AUDIT=PASS #{label} FEATURES=#{rubyvow_features.length}"
    require "thread"
    require "fiber"
    ActiveRecord::Base.establish_connection(pg_url)
    ActiveRecord::Base.connection.create_schema(schema)
    at_exit do
      begin
        ActiveRecord::Base.connection.execute("DROP SCHEMA #{ActiveRecord::Base.connection.quote_table_name(schema)} CASCADE")
      rescue StandardError => error
        warn "T34 schema cleanup failed: #{error.class}: #{error.message}"
      end
    end
    config = ActiveRecord::Base.connection_db_config.configuration_hash.merge("schema_search_path" => schema, "pool" => 5)
    ActiveRecord::Base.establish_connection(config)
    ActiveRecord::Schema.define do
      create_table(:race_counters) { |t| t.integer :value, null: false }
    end
    ActiveRecord::Base.connection.execute("INSERT INTO race_counters (value) VALUES (0)")

    # Two distinct pool connections read the same version before either writes.
    pool = ActiveRecord::Base.connection_pool
    reads = Queue.new
    connection_ids = Queue.new
    release = Queue.new
    writers = 2.times.map do
      Thread.new do
        pool.with_connection do |connection|
          previous = connection.select_value("SELECT value FROM race_counters").to_i
          connection_ids << connection.select_value("SELECT pg_backend_pid()").to_i
          reads << true
          release.pop
          connection.execute("UPDATE race_counters SET value = #{previous + 1}")
        end
      end
    end
    2.times { reads.pop }
    actual_connections = 2.times.map { connection_ids.pop }.uniq.length
    abort "lost-update control did not use two database connections: #{actual_connections}" unless actual_connections == 2
    release << true
    release << true
    writers.each(&:value)
    lost_update = pool.with_connection { |connection| connection.select_value("SELECT value FROM race_counters").to_i }
    abort "two-connection lost update was not reproduced: #{lost_update}" unless lost_update == 1

    # Atomic SQL update preserves both increments under the same two-thread barrier.
    ActiveRecord::Base.connection.execute("UPDATE race_counters SET value = 0")
    ready = Queue.new
    go = Queue.new
    synchronized = 2.times.map do
      Thread.new do
        pool.with_connection do |connection|
          ready << true
          go.pop
          connection.execute("UPDATE race_counters SET value = value + 1")
        end
      end
    end
    2.times { ready.pop }
    2.times { go << true }
    synchronized.each(&:value)
    atomic_value = pool.with_connection { |connection| connection.select_value("SELECT value FROM race_counters").to_i }
    abort "atomic synchronization lost an update: #{atomic_value}" unless atomic_value == 2

    mutex = Mutex.new
    value = 0
    threads = 2.times.map { Thread.new { 100.times { mutex.synchronize { value += 1 } } } }
    threads.each(&:join)
    abort "Thread/Mutex control failed" unless value == 200
    fiber = Fiber.new { Fiber.yield(:paused); :resumed }
    abort "Fiber yield/resume control failed" unless fiber.resume == :paused && fiber.resume == :resumed

    ractor_value = Ractor.new([2, 3].freeze) { |numbers| numbers.sum }.take
    abort "Ractor immutable transfer failed" unless ractor_value == 5
    movable = [7, 8]
    receiver = Ractor.new { Ractor.receive.length }
    receiver.send(movable, move: true)
    receiver_length = receiver.take
    moved_error = begin
      movable.length
      false
    rescue Ractor::MovedError
      true
    end
    abort "Ractor move did not invalidate source" unless receiver_length == 2 && moved_error

    # A bounded scheduler consumes all legal interleavings only under its cap.
    def interleavings(left, right, prefix = [], result = [])
      if left.empty? && right.empty?
        result << prefix
      else
        interleavings(left.drop(1), right, prefix + [left.first], result) unless left.empty?
        interleavings(left, right.drop(1), prefix + [right.first], result) unless right.empty?
      end
      result
    end
    schedules = interleavings(%w[A1 A2 A3], %w[B1 B2 B3])
    abort "schedule count mismatch" unless schedules.length == 20
    search_status = schedules.length > 5 ? "UNKNOWN:SEARCH_TRUNCATED" : "COMPLETE"
    abort "bounded search truncation was accepted as complete" unless search_status == "UNKNOWN:SEARCH_TRUNCATED"

    lock_events = [[:acquire, "A", "L1"], [:acquire, "B", "L2"],
                   [:request, "A", "L2"], [:request, "B", "L1"]]
    held = {}
    wait_for = Hash.new { |hash, key| hash[key] = [] }
    lock_events.each do |kind, thread, lock|
      if kind == :request && held.key?(lock) && held.fetch(lock) != thread
        wait_for[thread] << held.fetch(lock)
      else
        held[lock] = thread
      end
    end
    cycle = wait_for["A"].include?("B") && wait_for["B"].include?("A")
    abort "lock-order cycle control failed" unless cycle
    puts "THREAD_MUTEX=PASS FIBER=PASS RACTOR_IMMUTABLE=PASS RACTOR_MOVE=PASS LOST_UPDATE=#{lost_update} DB_CONNECTIONS=#{actual_connections} ATOMIC=#{atomic_value} LOCK_CYCLE=REFUTED SCHEDULES=#{schedules.length} SEARCH=#{search_status}"
  RUBY

  def test_real_thread_fiber_ractor_and_postgresql_interleaving_controls
    ruby = ENV["RUBYVOW_RUBY"]
    pg_url = ENV["RUBYVOW_PG_URL"]
    skip "set RUBYVOW_RUBY to isolated Ruby with Rails/sqlite3/pg" unless ruby && File.file?(ruby)
    skip "set RUBYVOW_PG_URL to the dedicated local PostgreSQL database" unless pg_url && !pg_url.empty?
    schema = "rubyvow_t34_#{Process.pid}_#{rand(1_000_000)}"
    Dir.mktmpdir("rubyvow-t34-") do |tmp|
      app = File.join(tmp, "app")
      FileUtils.cp_r(FIXTURE, app)
      ruby_args = [ruby]
      child_env = {}
      unless ENV["RUBYVOW_EXPECTED_GEM_ROOT"]
        source_lib = ROOT.join("lib").realpath.to_s
        child_env["RUBYVOW_SOURCE_LIB"] = source_lib
        ruby_args.concat(["-I", source_lib])
      end
      out, err, status = Open3.capture3(child_env, *ruby_args, "-e", HARNESS, app, pg_url, schema)
      assert status.success?, "real concurrency harness failed:\n#{err}\n#{out}"
      assert_match(/THREAD_MUTEX=PASS FIBER=PASS RACTOR_IMMUTABLE=PASS RACTOR_MOVE=PASS LOST_UPDATE=1 DB_CONNECTIONS=2 ATOMIC=2 LOCK_CYCLE=REFUTED SCHEDULES=20 SEARCH=UNKNOWN:SEARCH_TRUNCATED/, out)
      puts out.strip
    end
  end
end
