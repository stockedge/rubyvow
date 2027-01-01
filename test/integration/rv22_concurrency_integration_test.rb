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
    require "rubyvow/runtime/concurrency_model"
    expected_gem = ENV["RUBYVOW_EXPECTED_GEM_ROOT"]
    expected_root = File.realpath(expected_gem || ENV.fetch("RUBYVOW_SOURCE_LIB"))
    rubyvow_features = $LOADED_FEATURES.select { |path| path.include?("/lib/rubyvow/") || path.include?("\\lib\\rubyvow\\") }.map { |path| File.realpath(path) }
    abort "RubyVow feature escaped installed gem: #{rubyvow_features.inspect}" if
      rubyvow_features.empty? || rubyvow_features.any? { |path| !path.start_with?(expected_root + File::SEPARATOR) }
    label = expected_gem ? "GEM_ROOT=#{expected_root}" : "SOURCE_LIB=#{expected_root}"
    puts "RUBYVOW_LOAD_AUDIT=PASS #{label} FEATURES=#{rubyvow_features.length}"
    require "thread"
    require "fiber"
    require "timeout"
    bounded_pop = ->(queue, label) { Timeout.timeout(15, Timeout::Error, "timed out waiting for #{label}") { queue.pop } }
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
          bounded_pop.call(release, "database writer release")
          connection.execute("UPDATE race_counters SET value = #{previous + 1}")
        end
      end
    end
    2.times { bounded_pop.call(reads, "database read barrier") }
    actual_connections = 2.times.map { bounded_pop.call(connection_ids, "database connection id") }.uniq.length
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
          bounded_pop.call(go, "atomic update release")
          connection.execute("UPDATE race_counters SET value = value + 1")
        end
      end
    end
    2.times { bounded_pop.call(ready, "atomic update barrier") }
    2.times { go << true }
    synchronized.each(&:value)
    atomic_value = pool.with_connection { |connection| connection.select_value("SELECT value FROM race_counters").to_i }
    abort "atomic synchronization lost an update: #{atomic_value}" unless atomic_value == 2

    # Reproduce the same lost update in Ruby threads with an exact event witness.
    model = RubyVow::Runtime::ConcurrencyModel
    explored = model.interleavings({ "A" => %w[read write done], "B" => %w[read write done] }, limit: 20)
    abort "three-event interleaving enumeration incomplete" unless explored["status"] == "COMPLETE" && explored["explored"] == 20
    counterexamples = model.interleavings({ "A" => %w[read write], "B" => %w[read write] }, limit: 6)
    abort "two-event counterexample enumeration incomplete" unless counterexamples["status"] == "COMPLETE" && counterexamples["explored"] == 6
    lost_update_schedules = counterexamples.fetch("schedules").select { |events| model.replay_increment(events)["lost_update"] }
    abort "lost-update schedule count changed: #{lost_update_schedules.length}" unless lost_update_schedules.length == 4
    witness = lost_update_schedules.first
    abort "model counterexample missing" unless witness
    replay = model.replay_increment_in_threads(witness, timeout_seconds: 15)
    shared_counter = replay["shared_value"]
    unprotected = replay["synchronization"]
    abort "Ruby lost-update witness did not replay" unless replay["status"] == "REPLAYED" && replay["lost_update"] && shared_counter == 1
    abort "unsynchronized shared counter was not diagnosed" unless unprotected["status"] == "REFUTED"

    # Replay every event schedule against PostgreSQL. Each read and stale-value
    # write is granted through a per-actor queue, so host scheduling cannot
    # silently replace the model schedule. The barrier still uses two distinct
    # checked-out connections for every schedule.
    db_schedule_results = counterexamples.fetch("schedules").map do |schedule|
      ActiveRecord::Base.connection.execute("UPDATE race_counters SET value = 0")
      steps = { "A" => Queue.new, "B" => Queue.new }
      acknowledgements = { "A" => Queue.new, "B" => Queue.new }
      db_observed = Queue.new
      db_connections = Queue.new
      db_workers = %w[A B].to_h do |actor|
        [actor, Thread.new do
          pool.with_connection do |connection|
            db_connections << connection.select_value("SELECT pg_backend_pid()").to_i
            previous = nil
            loop do
              operation = bounded_pop.call(steps.fetch(actor), "database #{actor} replay step")
              if operation == "read"
                previous = connection.select_value("SELECT value FROM race_counters").to_i
              else
                raise ArgumentError, "database replay write without read" if previous.nil?
                connection.execute("UPDATE race_counters SET value = #{previous + 1}")
                previous = nil
              end
              event = { "actor" => actor, "operation" => operation }
              db_observed << event
              acknowledgements.fetch(actor) << true
            end
          end
        end]
      end
      begin
        db_pids = 2.times.map { bounded_pop.call(db_connections, "database replay connection") }.uniq
        abort "database schedule replay did not use two connections" unless db_pids.length == 2
        observed = schedule.map do |event|
          actor = event.fetch("actor")
          steps.fetch(actor) << event.fetch("operation")
          bounded_pop.call(acknowledgements.fetch(actor), "database replay acknowledgement")
          bounded_pop.call(db_observed, "database replay observed event")
        end
        modeled = model.replay_increment(schedule)
        compared = model.compare_replay(expected: schedule, observed: observed)
        actual = pool.with_connection { |connection| connection.select_value("SELECT value FROM race_counters").to_i }
        abort "database schedule event trace diverged" unless compared["status"] == "REPLAYED" && compared["all_events_consumed"]
        abort "database schedule result diverged: #{actual} vs #{modeled['value']}" unless actual == modeled.fetch("value")
        { "lost_update" => actual < 2, "value" => actual }
      ensure
        db_workers.each_value(&:kill)
        db_workers.each_value do |worker|
          worker.join(1)
          abort "database replay worker did not stop after cancellation" if worker.alive?
        end
      end
    end
    abort "not all six database schedules replayed" unless db_schedule_results.length == 6
    abort "database schedule outcomes disagree with model" unless
      db_schedule_results == counterexamples.fetch("schedules").map { |schedule| model.replay_increment(schedule).slice("lost_update", "value") }

    mutex_counter = 0
    mutex_accesses = Queue.new
    counter_mutex = Mutex.new
    safe_threads = %w[A B].map do |actor|
      Thread.new do
        counter_mutex.synchronize do
          previous = mutex_counter
          mutex_accesses << { "actor" => actor, "location" => "ruby_counter", "operation" => "read", "lock" => "counter_mutex" }
          mutex_counter = previous + 1
          mutex_accesses << { "actor" => actor, "location" => "ruby_counter", "operation" => "write", "lock" => "counter_mutex" }
        end
      end
    end
    safe_threads.each(&:value)
    safe_accesses = 4.times.map { mutex_accesses.pop }
    synchronization = model.audit_shared_accesses(safe_accesses)
    abort "Mutex-protected increment or synchronization audit failed" unless mutex_counter == 2 && synchronization["status"] == "PASS"

    mutex = Mutex.new
    value = 0
    threads = 2.times.map { Thread.new { 100.times { mutex.synchronize { value += 1 } } } }
    threads.each(&:join)
    abort "Thread/Mutex control failed" unless value == 200
    fiber = Fiber.new { Fiber.yield(:paused); :resumed }
    abort "Fiber yield/resume control failed" unless fiber.resume == :paused && fiber.resume == :resumed
    fiber_events = []
    fiber_a = Fiber.new { fiber_events << "A:start"; Fiber.yield; fiber_events << "A:finish" }
    fiber_b = Fiber.new { fiber_events << "B:start"; Fiber.yield; fiber_events << "B:finish" }
    [fiber_a, fiber_b, fiber_a, fiber_b].each(&:resume)
    abort "Fiber schedule interleaving/replay control failed" unless
      fiber_events == %w[A:start B:start A:finish B:finish]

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

    # Reproduce a lock-order cycle using real Mutex contention without blocking
    # forever; try_lock records the two waits for the independent event audit.
    lock_one = Mutex.new
    lock_two = Mutex.new
    lock_ready = Queue.new
    lock_release = Queue.new
    lock_probed = Queue.new
    lock_probe_release = Queue.new
    lock_events = Queue.new
    lock_threads = [["A", lock_one, lock_two, "L1", "L2"], ["B", lock_two, lock_one, "L2", "L1"]].map do |actor, own, other, own_name, other_name|
      Thread.new do
        own.lock
        lock_events << { "actor" => actor, "lock" => own_name, "operation" => "acquire" }
        lock_ready << actor
        begin
          bounded_pop.call(lock_release, "lock probe release #{actor}")
          if other.try_lock
            other.unlock
            lock_events << { "actor" => actor, "lock" => other_name, "operation" => "unexpected_acquire" }
          else
            lock_events << { "actor" => actor, "lock" => other_name, "operation" => "request" }
          end
          lock_probed << actor
          bounded_pop.call(lock_probe_release, "lock probe completion #{actor}")
        ensure
          own.unlock if own.owned?
          other.unlock if other.owned?
        end
      end
    end
    2.times { bounded_pop.call(lock_ready, "lock ownership barrier") }
    2.times { lock_release << true }
    2.times { bounded_pop.call(lock_probed, "opposing lock probe") }
    2.times { lock_probe_release << true }
    lock_threads.each(&:value)
    deadlock = model.lock_order_cycle(4.times.map { |index| bounded_pop.call(lock_events, "lock-order event #{index + 1}") })
    valid_cycle = [%w[A B A], %w[B A B]].include?(deadlock["cycle"])
    abort "real Mutex lock-order cycle was not detected" unless deadlock["status"] == "REFUTED" && valid_cycle

    truncated = model.interleavings({ "A" => %w[read write done], "B" => %w[read write done] }, limit: 5)
    abort "bounded search truncation was accepted as complete" unless truncated["status"] == "UNKNOWN:SEARCH_TRUNCATED" && !truncated["complete"]
    puts "THREAD_MUTEX=PASS FIBER=PASS FIBER_SCHEDULE=REPLAYED RACTOR_IMMUTABLE=PASS RACTOR_MOVE=PASS DB_LOST_UPDATE=#{lost_update} DB_CONNECTIONS=#{actual_connections} DB_ATOMIC=#{atomic_value} DB_SCHEDULE_REPLAYS=#{db_schedule_results.length} THREAD_LOST_UPDATE=#{shared_counter} THREAD_COUNTEREXAMPLE=#{replay['status']} SYNCHRONIZATION=#{synchronization['status']} LOCK_CYCLE=#{deadlock['status']} SCHEDULES=#{explored['explored']} RMW_SCHEDULES=#{counterexamples['explored']} LOST_UPDATE_SCHEDULES=#{lost_update_schedules.length} SEARCH=#{truncated['status']}"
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
      harness_path = File.join(tmp, "rv22_harness.rb")
      File.write(harness_path, HARNESS)
      out, err, status = Open3.capture3(child_env, *ruby_args, harness_path, app, pg_url, schema)
      assert status.success?, "real concurrency harness failed:\n#{err}\n#{out}"
      assert_match(/THREAD_MUTEX=PASS FIBER=PASS FIBER_SCHEDULE=REPLAYED RACTOR_IMMUTABLE=PASS RACTOR_MOVE=PASS DB_LOST_UPDATE=1 DB_CONNECTIONS=2 DB_ATOMIC=2 DB_SCHEDULE_REPLAYS=6 THREAD_LOST_UPDATE=1 THREAD_COUNTEREXAMPLE=REPLAYED SYNCHRONIZATION=PASS LOCK_CYCLE=REFUTED SCHEDULES=20 RMW_SCHEDULES=6 LOST_UPDATE_SCHEDULES=4 SEARCH=UNKNOWN:SEARCH_TRUNCATED/, out)
      puts out.strip
    end
  end
end
