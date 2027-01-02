# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "json"
require "digest"
require "pathname"
require "tmpdir"
require "fileutils"
require "rubyvow/ir/expression"
require "rubyvow/rails/policy_contract"

class T12Test < Minitest::Test
  PROJECT_ROOT = Pathname(__dir__).join("../..").realpath
  FIXTURE = PROJECT_ROOT.join("test/fixtures/t12_rails_policy")

  SCENARIO_C_OBSERVER_SOURCE = <<~'RUBY'
    require "json"
    require "socket"
    require "net/http"

    class ScenarioCOutboundAttempt < StandardError; end
    module ScenarioCObserver
      class << self
        attr_accessor :phase
        def events = (@events ||= [])
        def record_process(api, args)
          offset = args.first.is_a?(Hash) ? 1 : 0
          first = args[offset]
          first = first.first if first.is_a?(Array)
          executable = File.basename(first.to_s).downcase
          kind = if executable.match?(/\A(?:z3|lean)(?:\.exe)?\z/)
                   "checker"
                 elsif executable.match?(/\Aruby(?:w)?(?:\.exe)?\z/) && phase == "removal" &&
                     args.any? { |arg| arg.to_s.include?("GEM_REMOVED=") }
                   "test_probe"
                 else
                   "service_candidate"
                 end
          events << { "phase" => phase || "startup", "kind" => kind,
            "api" => api, "executable" => executable }
        end
        def record_network(api, destination)
          events << { "phase" => phase || "startup", "kind" => "outbound_attempt",
            "api" => api, "destination" => destination.to_s[0, 160] }
        end
        def report
          { "process_starts" => events.select { |event| event.fetch("kind") != "outbound_attempt" },
            "service_starts" => events.select { |event| event.fetch("kind") == "service_candidate" },
            "outbound_attempts" => events.select { |event| event.fetch("kind") == "outbound_attempt" } }
        end
      end
    end

    module ScenarioCProcessObserver
      def spawn(*args, **kwargs, &block)
        ScenarioCObserver.record_process("Process.spawn", args)
        super
      end
      def exec(*args, **kwargs, &block)
        ScenarioCObserver.record_process("Process.exec", args)
        super
      end
    end
    Process.singleton_class.prepend(ScenarioCProcessObserver)

    module ScenarioCKernelObserver
      def system(*args, **kwargs, &block)
        ScenarioCObserver.record_process("Kernel.system", args)
        super
      end
      def spawn(*args, **kwargs, &block)
        ScenarioCObserver.record_process("Kernel.spawn", args)
        super
      end
      def exec(*args, **kwargs, &block)
        ScenarioCObserver.record_process("Kernel.exec", args)
        super
      end
    end
    Kernel.prepend(ScenarioCKernelObserver)

    module ScenarioCIOObserver
      def popen(*args, **kwargs, &block)
        ScenarioCObserver.record_process("IO.popen", args)
        super
      end
    end
    IO.singleton_class.prepend(ScenarioCIOObserver)

    module ScenarioCSocketObserver
      def connect(address)
        ScenarioCObserver.record_network("Socket#connect", address)
        raise ScenarioCOutboundAttempt, "blocked outbound socket attempt"
      end
    end
    Socket.prepend(ScenarioCSocketObserver)

    module ScenarioCSocketFactoryObserver
      def tcp(host, *args, **kwargs, &block)
        ScenarioCObserver.record_network("Socket.tcp", host)
        raise ScenarioCOutboundAttempt, "blocked outbound TCP attempt"
      end
      def getaddrinfo(host, *args, **kwargs)
        ScenarioCObserver.record_network("Socket.getaddrinfo", host)
        raise ScenarioCOutboundAttempt, "blocked outbound name lookup"
      end
    end
    Socket.singleton_class.prepend(ScenarioCSocketFactoryObserver)

    module ScenarioCTCPSocketObserver
      def new(host, *args, **kwargs, &block)
        ScenarioCObserver.record_network("TCPSocket.new", host)
        raise ScenarioCOutboundAttempt, "blocked outbound TCP socket"
      end
      alias open new
    end
    TCPSocket.singleton_class.prepend(ScenarioCTCPSocketObserver)

    module ScenarioCUDPObserver
      def connect(host, port)
        ScenarioCObserver.record_network("UDPSocket#connect", "#{host}:#{port}")
        raise ScenarioCOutboundAttempt, "blocked outbound UDP socket"
      end
    end
    UDPSocket.prepend(ScenarioCUDPObserver)

    module ScenarioCNetHTTPObserver
      def connect
        ScenarioCObserver.record_network("Net::HTTP#connect", "#{address}:#{port}")
        raise ScenarioCOutboundAttempt, "blocked outbound HTTP connection"
      end
    end
    Net::HTTP.prepend(ScenarioCNetHTTPObserver)
  RUBY

  RAILS_HARNESS = SCENARIO_C_OBSERVER_SOURCE + <<~'RUBY'
    app_root, gem_home, contract_path, spec_path, truth_table_path, base_gem_path = ARGV
    ScenarioCObserver.phase = "baseline"
    ENV["RAILS_ENV"] = "test"
    Dir.chdir(app_root)
    repaired_policy_path = ENV["RUBYVOW_T40_REPAIRED_POLICY"]
    if repaired_policy_path && !repaired_policy_path.empty?
      require "digest"
      repaired_policy_path = File.realpath(repaired_policy_path)
      File.binwrite(File.join(app_root, "app/policies/document_policy.rb"), File.binread(repaired_policy_path))
      puts "T40_REPAIRED_POLICY_LOADED=#{Digest::SHA256.file(repaired_policy_path).hexdigest}"
    end
    require "fileutils"
    require "open3"
    require File.join(app_root, "config/environment")
    require "rack/mock"

    recognized = Rails.application.routes.recognize_path("/documents/1/authorize", method: :post)
    abort "T12 route did not resolve: #{recognized.inspect}" unless
      recognized[:controller] == "t12" && recognized[:action] == "authorize"
    ActiveRecord::MigrationContext.new(File.join(app_root, "db/migrate")).migrate
    actor = User.create!(tenant_id: 20, admin: true)
    document = Document.create!(tenant_id: 10, owner_id: 7, status: "pending")
    rack = Rack::MockRequest.new(Rails.application)
    request = ->(query = "") do
      rack.post("/documents/#{document.id}/authorize#{query}",
                "HTTP_X_ACTOR_ID" => actor.id.to_s, "HTTP_HOST" => "example.test")
    end
    request_with_document_update_trace = ->(call) do
      updates = []
      subscriber = ActiveSupport::Notifications.subscribe("sql.active_record") do |_name, _start, _finish, _id, payload|
        sql = payload[:sql].to_s
        updates << sql if sql.match?(/\A\s*UPDATE\b/i) && sql.match?(/\bdocuments\b/i)
      end
      begin
        [call.call, updates]
      ensure
        ActiveSupport::Notifications.unsubscribe(subscriber)
      end
    end

    baseline, baseline_updates = request_with_document_update_trace.call(request)
    baseline_state = Document.find(document.id).status
    abort "baseline denied result mismatch: #{baseline.status}/#{baseline_state}" unless
      baseline.status == 403 && baseline_state == "pending"
    abort "denied request reached protected document update: #{baseline_updates.inspect}" unless baseline_updates.empty?
    baseline_observation = ScenarioCObserver.report

    ScenarioCObserver.phase = "installed_gem"
    require "rubyvow"
    installed_gem = Gem.loaded_specs.fetch("rubyvow")
    abort "RubyVow loaded outside isolated GEM_HOME: #{installed_gem.full_gem_path}" unless
      File.expand_path(installed_gem.full_gem_path).start_with?(File.expand_path(gem_home))
    loaded_rubyvow_features = $LOADED_FEATURES.select { |path| path.include?("/rubyvow/") || path.include?("\\rubyvow\\") }.map { |path| File.realpath(path) }
    abort "RubyVow feature loaded outside installed gem: #{loaded_rubyvow_features.inspect}" if
      loaded_rubyvow_features.empty? || loaded_rubyvow_features.any? do |path|
        !path.start_with?(File.realpath(installed_gem.full_gem_path) + File::SEPARATOR)
      end
    partial_document = Document.select(:id).find(document.id)
    lazy_sql = []
    lazy_subscription = ActiveSupport::Notifications.subscribe("sql.active_record") do |_name, _start, _finish, _id, payload|
      lazy_sql << payload[:sql].to_s if payload[:sql].to_s.match?(/\A\s*SELECT\b/i)
    end
    begin
      begin
        RubyVow::Rails::Snapshot.new(source_class: Document,
          attributes: %i[owner_id tenant_id],
          types: { owner_id: Integer, tenant_id: Integer }).capture!(partial_document)
        abort "snapshot accepted an unloaded ActiveRecord column"
      rescue RubyVow::Rails::SnapshotError
        # A partial model is rejected before a lazy database read.
      end
    ensure
      ActiveSupport::Notifications.unsubscribe(lazy_subscription)
    end
    abort "snapshot triggered a lazy ActiveRecord query: #{lazy_sql.inspect}" unless lazy_sql.empty?
    Document.belongs_to :owner, class_name: "User", foreign_key: "owner_id", optional: true
    association_sql = []
    association_subscription = ActiveSupport::Notifications.subscribe("sql.active_record") do |_name, _start, _finish, _id, payload|
      association_sql << payload[:sql].to_s if payload[:sql].to_s.match?(/\A\s*SELECT\b/i)
    end
    begin
      begin
        RubyVow::Rails::Snapshot.new(source_class: Document, attributes: [:owner], types: { owner: String }).capture!(document)
        abort "snapshot accepted an association as a declared value"
      rescue RubyVow::Rails::SnapshotError
        # Associations are rejected from metadata without loading them.
      end
    ensure
      ActiveSupport::Notifications.unsubscribe(association_subscription)
    end
    abort "snapshot loaded an ActiveRecord association: #{association_sql.inspect}" unless association_sql.empty?
    controller_path = File.join(app_root, "app/controllers/t12_controller.rb")
    controller_source = File.read(controller_path)
    original_controller_source = controller_source.dup
    actor_load = '    actor = User.find(request.headers.fetch("HTTP_X_ACTOR_ID"))'
    document_load = '    document = Document.find(params.fetch(:id))'
    abort "Rails controller actor load changed unexpectedly" unless controller_source.include?(actor_load)
    abort "Rails controller document load changed unexpectedly" unless controller_source.include?(document_load)
    controller_source.sub!(actor_load, <<~'SNAPSHOT_ACTOR'.chomp)
          actor_record = User.find(request.headers.fetch("HTTP_X_ACTOR_ID"))
          actor = RubyVow::Rails::Snapshot.new(source_class: User,
            attributes: %i[id tenant_id admin],
            types: { id: Integer, tenant_id: Integer, admin: :bool }).capture!(actor_record)
    SNAPSHOT_ACTOR
    controller_source.sub!(document_load, <<~'SNAPSHOT_DOCUMENT'.chomp)
          document = Document.find(params.fetch(:id))
          document_snapshot = RubyVow::Rails::Snapshot.new(source_class: Document,
            attributes: %i[owner_id tenant_id],
            types: { owner_id: Integer, tenant_id: Integer }).capture!(document)
    SNAPSHOT_DOCUMENT
    policy_call = '    return head :forbidden unless policy.allowed?(actor, document)'
    abort "Rails controller policy call changed unexpectedly" unless controller_source.include?(policy_call)
    controller_source.sub!(policy_call, '    return head :forbidden unless policy.allowed?(actor, document_snapshot)')
    File.write(controller_path, controller_source)
    Rails.application.reloader.reload!
    puts "RUBYVOW_LOAD_AUDIT=PASS GEM_ROOT=#{File.realpath(installed_gem.full_gem_path)} FEATURES=#{loaded_rubyvow_features.length}"
    policy_source_path = File.join(app_root, "app/policies/document_policy.rb")
    policy_field_mapping = {
      "same_tenant" => "actor.tenant_id == document.tenant_id",
      "admin" => "actor.admin",
      "owner" => "actor.id == document.owner_id"
    }
    policy_snapshot_fields = {
      "actor" => { "id" => "Integer", "tenant_id" => "Integer", "admin" => "Bool" },
      "document" => { "owner_id" => "Integer", "tenant_id" => "Integer" }
    }
    source_contract_binding = RubyVow::Rails::PolicyContract.audit(
      implementation_path: policy_source_path, contract_path: contract_path,
      target: "DocumentPolicy.allowed?", contract_target: "DocumentPolicyContract.allowed?",
      field_mapping: policy_field_mapping, snapshot_fields: policy_snapshot_fields
    )
    abort "production policy does not match the checked contract: #{source_contract_binding.inspect}" unless
      source_contract_binding["status"] == "SOURCE_BOUND"
    loaded_policy_path = File.realpath(DocumentPolicy.method(:allowed?).source_location.fetch(0))
    abort "loaded policy method does not come from audited source: #{loaded_policy_path}" unless
      loaded_policy_path == File.realpath(policy_source_path)
    mutant_source_binding = RubyVow::Rails::PolicyContract.audit(
      implementation_path: File.join(app_root, "app/policies/mutated_document_policy.rb"),
      contract_path: contract_path, target: "MutatedDocumentPolicy.allowed?",
      contract_target: "DocumentPolicyContract.allowed?", field_mapping: policy_field_mapping,
      snapshot_fields: policy_snapshot_fields
    )
    abort "admin-before-tenant source mutation was not rejected: #{mutant_source_binding.inspect}" unless
      mutant_source_binding["status"] == "REJECTED" &&
      mutant_source_binding["reason_code"] == "POLICY_SOURCE_CONTRACT_MISMATCH"
    snapshot_sql = []
    snapshot_subscription = ActiveSupport::Notifications.subscribe("sql.active_record") do |_name, _start, _finish, _id, payload|
      sql = payload[:sql].to_s
      snapshot_sql << sql if sql.match?(/\A\s*SELECT\b/i) && sql.match?(/\b(?:users|documents)\b/i)
    end
    begin
      gem_stage = request.call
    ensure
      ActiveSupport::Notifications.unsubscribe(snapshot_subscription)
    end
    abort "snapshot boundary caused an unexpected model query count: #{snapshot_sql.inspect}" unless
      snapshot_sql.count { |sql| sql.match?(/\bFROM\s+"?users"?/i) } == 1 && snapshot_sql.count { |sql| sql.match?(/\bFROM\s+"?documents"?/i) } == 1
    gem_stage_state = Document.find(document.id).status
    abort "gem stage changed request behavior" unless gem_stage.status == baseline.status && gem_stage_state == baseline_state

    ScenarioCObserver.phase = "contract_only"
    contract_report = RubyVow::Core.check(contract_path)
    unless contract_report[:status] == "SMT_VALID" && contract_report[:complete] == false &&
        contract_report.fetch(:obligations).all? do |obligation|
          obligation[:status] == "SMT_VALID" && obligation.dig(:evidence, :lean_valid) == true &&
            obligation.dig(:evidence, :z3).to_s.match?(/unsat/i)
        end
      abort "Boolean policy proof failed: #{contract_report[:status]} #{contract_report[:obligations].inspect}"
    end
    policy_source_path = File.join(app_root, "app/policies/document_policy.rb")
    policy_field_mapping = {
      "same_tenant" => "actor.tenant_id == document.tenant_id",
      "admin" => "actor.admin",
      "owner" => "actor.id == document.owner_id"
    }
    policy_snapshot_fields = {
      "actor" => { "id" => "Integer", "tenant_id" => "Integer", "admin" => "Bool" },
      "document" => { "owner_id" => "Integer", "tenant_id" => "Integer" }
    }
    source_contract_binding = RubyVow::Rails::PolicyContract.audit(
      implementation_path: policy_source_path, contract_path: contract_path,
      target: "DocumentPolicy.allowed?", contract_target: "DocumentPolicyContract.allowed?",
      field_mapping: policy_field_mapping, snapshot_fields: policy_snapshot_fields
    )
    abort "production policy does not match the checked contract: #{source_contract_binding.inspect}" unless
      source_contract_binding["status"] == "SOURCE_BOUND"
    loaded_policy_path = File.realpath(DocumentPolicy.method(:allowed?).source_location.fetch(0))
    abort "loaded policy method does not come from audited source: #{loaded_policy_path}" unless
      loaded_policy_path == File.realpath(policy_source_path)
    mutant_source_binding = RubyVow::Rails::PolicyContract.audit(
      implementation_path: File.join(app_root, "app/policies/mutated_document_policy.rb"),
      contract_path: contract_path, target: "MutatedDocumentPolicy.allowed?",
      contract_target: "DocumentPolicyContract.allowed?", field_mapping: policy_field_mapping,
      snapshot_fields: policy_snapshot_fields
    )
    abort "admin-before-tenant source mutation was not rejected: #{mutant_source_binding.inspect}" unless
      mutant_source_binding["status"] == "REJECTED" &&
      mutant_source_binding["reason_code"] == "POLICY_SOURCE_CONTRACT_MISMATCH"
    puts "T12_POLICY_SOURCE_BINDING=SOURCE_BOUND DIGEST=#{source_contract_binding.fetch('binding_digest')} MUTANT=REJECTED"
    parsed_contract = RubyVow::Frontend::Source.new(contract_path, File.read(contract_path)).parse
    parsed_method = parsed_contract.methods.fetch(0)
    expression = RubyVow::IR::Expression.new(parsed_method.fetch(:body))
    oracle = JSON.parse(File.read(truth_table_path)).fetch("truth_table")
    oracle.each do |row|
      env = row.slice("same_tenant", "admin", "owner")
      actual = expression.evaluate(env)
      abort "Bool truth table mismatch for #{env.inspect}: #{actual.inspect}" unless actual == row.fetch("allowed")
    end
    puts "T40_PHASE=language BOOL_ROWS=#{oracle.length}"
    ScenarioCObserver.phase = "installed_runtime"
    if repaired_policy_path && !repaired_policy_path.empty?
      saved_actor = actor
      saved_document = document
      oracle.each do |row|
        actor = User.create!(tenant_id: row.fetch("same_tenant") ? 10 : 20, admin: row.fetch("admin"))
        document = Document.create!(tenant_id: 10,
          owner_id: row.fetch("owner") ? actor.id : actor.id + 10_000, status: "pending")
        response, updates = request_with_document_update_trace.call(request)
        actual = response.status == 204
        state = Document.find(document.id).status
        expected = row.fetch("allowed")
        abort "T40 repaired Rack policy mismatch for #{row.inspect}: #{response.status}/#{state}" unless
          actual == expected && state == (expected ? "approved" : "pending")
        abort "T40 repaired Rack update ordering mismatch for #{row.inspect}: #{updates.inspect}" unless
          updates.length == (expected ? 1 : 0)
      end
      actor = saved_actor
      document = saved_document
      puts "T40_REPAIRED_RACK=#{oracle.length}:PASS"
    end
    mutant_source = File.read(contract_path).sub(
      "    same_tenant && (admin || owner)\n",
      "    admin || (same_tenant && owner)\n"
    )
    mutant_path = File.join(app_root, "specs/document_policy_mutant.rbv")
    File.write(mutant_path, mutant_source)
    mutant_report = RubyVow::Core.check(mutant_path)
    unless mutant_report[:status] == "REFUTED" && mutant_report.fetch(:obligations).any? { |obligation| obligation[:status] == "REFUTED" }
      abort "inverted Boolean policy was not refuted: #{mutant_report[:status]} #{mutant_report[:obligations].inspect}"
    end
    witness = mutant_report.fetch(:obligations).find { |obligation| obligation[:status] == "REFUTED" }.fetch(:counterexample)
    unless witness && witness["same_tenant"] == false && witness["admin"] == true && witness["owner"] == false
      abort "policy mutant lacks cross-tenant admin witness: #{witness.inspect}"
    end
    contract_stage = request.call
    contract_state = Document.find(document.id).status
    abort "contract stage changed request behavior" unless contract_stage.status == baseline.status && contract_state == baseline_state

    before_reload = DocumentPolicy
    policy_binding = RubyVow::Runtime::ProofBinding.capture(target: "DocumentPolicy.allowed?",
      dependencies: ["RubyVow::Rails::Snapshot::Value#method_missing"])
    abort "runtime policy binding was not captured: #{policy_binding.inspect}" unless policy_binding["status"] == "BOUND"
    Rails.application.reloader.reload!
    after_reload = DocumentPolicy
    abort "Zeitwerk reload reused stale DocumentPolicy" if before_reload.equal?(after_reload)
    reload_binding = RubyVow::Runtime::ProofBinding.validate(policy_binding)
    abort "Rails reload did not stale the old policy binding: #{reload_binding.inspect}" unless reload_binding["status"] == "STALE"
    begin
      RubyVow::Runtime::ProofBinding.guard(policy_binding) { DocumentPolicy.allowed?(actor, document) }
      abort "runtime guard reused a DocumentPolicy binding after Rails reload"
    rescue RubyVow::Runtime::ProofBinding::StaleProofBinding
      # The old proof lease is quarantined before dispatch after class reload.
    end
    reload_stage = request.call
    reload_state = Document.find(document.id).status
    abort "reload changed authorization behavior: status=#{reload_stage.status} body=#{reload_stage.body.inspect} state=#{reload_state}" unless
      reload_stage.status == baseline.status && reload_state == "pending"

    mutant, mutant_updates = request_with_document_update_trace.call(-> { request.call("?mutant=1") })
    mutant_state = Document.find(document.id).status
    abort "admin-before-tenant mutant did not expose counterexample: #{mutant.status}/#{mutant_state} updates=#{mutant_updates.inspect} body=#{mutant.body.inspect}" unless
      mutant.status == 204 && mutant_state == "approved" && mutant_updates.length == 1

    require "rspec/core"
    rspec_status = RSpec::Core::Runner.run([spec_path])
    abort "RSpec policy suite failed: #{rspec_status}" unless rspec_status.zero?
    File.write(controller_path, original_controller_source)
    installed_observation = ScenarioCObserver.report
    gem_path = File.realpath(installed_gem.full_gem_path)
    gem_spec_path = File.realpath(installed_gem.loaded_from)
    abort "RubyVow gem path escaped the isolated GEM_HOME" unless gem_path.start_with?(File.expand_path(gem_home) + File::SEPARATOR)
    abort "RubyVow gemspec escaped the isolated GEM_HOME" unless gem_spec_path.start_with?(File.expand_path(gem_home) + File::SEPARATOR)
    FileUtils.rm_rf(gem_path)
    FileUtils.rm_f(gem_spec_path)
    ScenarioCObserver.phase = "removal"
    removed_env = { "GEM_HOME" => gem_home, "GEM_PATH" => [gem_home, base_gem_path].join(File::PATH_SEPARATOR),
      "RUBYOPT" => nil, "RAILS_ENV" => "test" }
    removed_probe = <<~'REMOVED_RUBY'
      require "json"
      require "socket"
      require "net/http"
      class ScenarioCRemovedNetworkAttempt < StandardError; end
      module ScenarioCRemovedObserver
        class << self
          attr_accessor :phase
          def events = (@events ||= [])
          def process(api, args)
            offset = args.first.is_a?(Hash) ? 1 : 0
            command = args[offset]
            command = command.first if command.is_a?(Array)
            events << { "phase" => phase, "kind" => "service_candidate", "api" => api,
              "executable" => File.basename(command.to_s).downcase }
          end
          def network(api, destination)
            events << { "phase" => phase, "kind" => "outbound_attempt", "api" => api,
              "destination" => destination.to_s[0, 160] }
          end
          def report
            { "process_starts" => events.select { |event| event.fetch("kind") != "outbound_attempt" },
              "service_starts" => events.select { |event| event.fetch("kind") == "service_candidate" },
              "outbound_attempts" => events.select { |event| event.fetch("kind") == "outbound_attempt" } }
          end
        end
      end
      module ScenarioCRemovedProcessObserver
        def spawn(*args, **kwargs, &block)
          ScenarioCRemovedObserver.process("Process.spawn", args)
          super
        end
        def exec(*args, **kwargs, &block)
          ScenarioCRemovedObserver.process("Process.exec", args)
          super
        end
      end
      Process.singleton_class.prepend(ScenarioCRemovedProcessObserver)
      module ScenarioCRemovedKernelObserver
        def system(*args, **kwargs, &block)
          ScenarioCRemovedObserver.process("Kernel.system", args)
          super
        end
        def spawn(*args, **kwargs, &block)
          ScenarioCRemovedObserver.process("Kernel.spawn", args)
          super
        end
        def exec(*args, **kwargs, &block)
          ScenarioCRemovedObserver.process("Kernel.exec", args)
          super
        end
      end
      Kernel.prepend(ScenarioCRemovedKernelObserver)
      module ScenarioCRemovedIOObserver
        def popen(*args, **kwargs, &block)
          ScenarioCRemovedObserver.process("IO.popen", args)
          super
        end
      end
      IO.singleton_class.prepend(ScenarioCRemovedIOObserver)
      module ScenarioCRemovedSocketObserver
        def connect(address)
          ScenarioCRemovedObserver.network("Socket#connect", address)
          raise ScenarioCRemovedNetworkAttempt, "blocked outbound socket attempt"
        end
      end
      Socket.prepend(ScenarioCRemovedSocketObserver)
      module ScenarioCRemovedSocketFactoryObserver
        def tcp(host, *args, **kwargs, &block)
          ScenarioCRemovedObserver.network("Socket.tcp", host)
          raise ScenarioCRemovedNetworkAttempt, "blocked outbound TCP attempt"
        end
        def getaddrinfo(host, *args, **kwargs)
          ScenarioCRemovedObserver.network("Socket.getaddrinfo", host)
          raise ScenarioCRemovedNetworkAttempt, "blocked outbound name lookup"
        end
      end
      Socket.singleton_class.prepend(ScenarioCRemovedSocketFactoryObserver)
      module ScenarioCRemovedTCPSocketObserver
        def new(host, *args, **kwargs, &block)
          ScenarioCRemovedObserver.network("TCPSocket.new", host)
          raise ScenarioCRemovedNetworkAttempt, "blocked outbound TCP socket"
        end
        alias open new
      end
      TCPSocket.singleton_class.prepend(ScenarioCRemovedTCPSocketObserver)
      module ScenarioCRemovedUDPObserver
        def connect(host, port)
          ScenarioCRemovedObserver.network("UDPSocket#connect", "#{host}:#{port}")
          raise ScenarioCRemovedNetworkAttempt, "blocked outbound UDP socket"
        end
      end
      UDPSocket.prepend(ScenarioCRemovedUDPObserver)
      module ScenarioCRemovedNetHTTPObserver
        def connect
          ScenarioCRemovedObserver.network("Net::HTTP#connect", "#{address}:#{port}")
          raise ScenarioCRemovedNetworkAttempt, "blocked outbound HTTP connection"
        end
      end
      Net::HTTP.prepend(ScenarioCRemovedNetHTTPObserver)

      ScenarioCRemovedObserver.phase = "removal"
      app_root = ARGV.fetch(0)
      gem_home = ARGV.fetch(1)
      Dir.chdir(app_root)
      require File.join(app_root, "config/environment")
      require "rack/mock"
      abort "RubyVow gemspec remained after removal" unless Dir.glob(File.join(gem_home, "specifications", "rubyvow-*.gemspec")).empty?
      actor = User.find_by!(tenant_id: 20, admin: true)
      document = Document.find_by!(tenant_id: 10)
      document.update!(status: "pending")
      response = Rack::MockRequest.new(Rails.application).post("/documents/#{document.id}/authorize",
        "HTTP_X_ACTOR_ID" => actor.id.to_s, "HTTP_HOST" => "example.test")
      state = Document.find(document.id).status
      abort "removal changed the baseline policy: #{response.status}/#{state}" unless response.status == 403 && state == "pending"
      abort "RubyVow unexpectedly loaded after gem removal" if Gem.loaded_specs.key?("rubyvow")
      rubyvow_features = $LOADED_FEATURES.select { |path| path.include?("/rubyvow/") || path.include?("\\rubyvow\\") }
      abort "RubyVow code remained loaded after gem removal: #{rubyvow_features.inspect}" unless rubyvow_features.empty?
      puts "GEM_REMOVED=403:pending GEMSPEC=ABSENT LOADED_SPEC=ABSENT"
      puts "SCENARIO_C_REMOVED_OBSERVATION=#{JSON.generate(ScenarioCRemovedObserver.report)}"
    REMOVED_RUBY
    removed_probe_path = File.join(File.dirname(app_root), "t12-removed-gem-probe.rb")
    File.write(removed_probe_path, removed_probe)
    removed_out, removed_err, removed_status = Open3.capture3(removed_env, RbConfig.ruby,
      removed_probe_path, app_root, gem_home)
    abort "removed-gem Rails probe failed: #{removed_err} #{removed_out}" unless removed_status.success?
    removed_observation_line = removed_out.lines.find { |line| line.start_with?("SCENARIO_C_REMOVED_OBSERVATION=") }
    abort "removed-gem Rails probe omitted process/network observations" unless removed_observation_line
    removed_observation = JSON.parse(removed_observation_line.delete_prefix("SCENARIO_C_REMOVED_OBSERVATION="))
    stage_observations = { "baseline" => baseline_observation, "installed" => installed_observation,
      "removed" => removed_observation }
    service_counts = stage_observations.transform_values { |observation| Array(observation["service_starts"]).length }
    network_counts = stage_observations.transform_values { |observation| Array(observation["outbound_attempts"]).length }
    process_counts = stage_observations.transform_values { |observation| Array(observation["process_starts"]).length }
    abort "unexpected service process starts across scenario C phases: #{service_counts.inspect}" unless service_counts.values.all?(&:zero?)
    abort "unexpected outbound network attempts across scenario C phases: #{network_counts.inspect}" unless network_counts.values.all?(&:zero?)
    verifier_processes = installed_observation.fetch("process_starts").select { |event| event.fetch("kind") == "checker" }
    other_processes = installed_observation.fetch("process_starts").reject { |event| event.fetch("kind") == "checker" }
    abort "unexpected installed-phase process starts: #{other_processes.inspect}" unless other_processes.empty?
    abort "unexpected baseline/removed subprocess starts: #{process_counts.inspect}" unless
      process_counts.fetch("baseline").zero? && process_counts.fetch("removed").zero?
    observation = { "baseline" => baseline_observation, "installed" => installed_observation,
      "removed" => removed_observation, "service_start_counts" => service_counts,
      "process_start_counts" => process_counts, "outbound_attempt_counts" => network_counts,
      "verifier_process_starts" => verifier_processes,
      "scope" => "Ruby Process.spawn, Kernel.system/spawn, IO.popen plus Ruby Socket/TCP/UDP/Net::HTTP hooks",
      "limitations" => ["Ruby-level hooks do not observe subprocesses or sockets opened by native extensions or direct OS syscalls",
        "the outer test runner and gem build/install processes are outside the Rails harness observation window"] }
    puts "SCENARIO_C_OBSERVATION=#{JSON.generate(observation)}"
    puts ["BASELINE=#{baseline.status}:#{baseline_state} GEM=#{gem_stage.status}:#{gem_stage_state}",
          "CONTRACT=#{contract_stage.status}:#{contract_state} RELOAD=#{reload_stage.status}",
          "MUTANT=#{mutant.status}:#{mutant_state} DENIED_UPDATES=#{baseline_updates.length} MUTANT_UPDATES=#{mutant_updates.length} CONTRACT_CHECK=#{contract_report[:status]} LEAN=VALID Z3=UNSAT BOOL_ROWS=#{oracle.length} INVERTED=#{mutant_report[:status]} RSpec=PASS GEM_REMOVED=403:pending GEMSPEC=ABSENT"].join(" ")
    puts "POLICY_SOURCE=SOURCE_BOUND POLICY_BINDING=#{source_contract_binding.fetch('binding_digest')}"
  RUBY

  def test_ir_counterexample_detects_admin_before_tenant_check
    fixture = JSON.parse(PROJECT_ROOT.join("test/fixtures/document_policy_conformance.json").read)
    source = RubyVow::IR::Expression.new(fixture.fetch("policy_ir"))
    mutant = RubyVow::IR::Expression.new("admin || (same_tenant && owner)")
    env = { "same_tenant" => false, "admin" => true, "owner" => false }
    assert_equal false, source.evaluate(env)
    assert_equal true, mutant.evaluate(env)
  end

  def test_production_policy_ast_is_bound_to_the_checked_contract_and_mutants_rejected
    implementation = FIXTURE.join("app/policies/document_policy.rb").to_s
    contract = FIXTURE.join("specs/document_policy.rbv").to_s
    mapping = {
      "same_tenant" => "actor.tenant_id == document.tenant_id",
      "admin" => "actor.admin",
      "owner" => "actor.id == document.owner_id"
    }
    snapshot_fields = {
      "actor" => { "id" => "Integer", "tenant_id" => "Integer", "admin" => "Bool" },
      "document" => { "owner_id" => "Integer", "tenant_id" => "Integer" }
    }
    binding = RubyVow::Rails::PolicyContract.audit(
      implementation_path: implementation, contract_path: contract,
      target: "DocumentPolicy.allowed?", contract_target: "DocumentPolicyContract.allowed?",
      field_mapping: mapping, snapshot_fields: snapshot_fields
    )
    assert_equal "SOURCE_BOUND", binding["status"], binding.inspect
    assert_match(/\A[0-9a-f]{64}\z/, binding.fetch("implementation_digest"))
    assert_match(/\A[0-9a-f]{64}\z/, binding.fetch("contract_digest"))
    assert_match(/\A[0-9a-f]{64}\z/, binding.fetch("binding_digest"))

    mutant = RubyVow::Rails::PolicyContract.audit(
      implementation_path: FIXTURE.join("app/policies/mutated_document_policy.rb").to_s,
      contract_path: contract, target: "MutatedDocumentPolicy.allowed?",
      contract_target: "DocumentPolicyContract.allowed?", field_mapping: mapping,
      snapshot_fields: snapshot_fields
    )
    assert_equal "REJECTED", mutant["status"], mutant.inspect
    assert_equal "POLICY_SOURCE_CONTRACT_MISMATCH", mutant["reason_code"]

    invalid_snapshot_types = Marshal.load(Marshal.dump(snapshot_fields))
    invalid_snapshot_types.fetch("actor")["admin"] = "Integer"
    snapshot_type_mismatch = RubyVow::Rails::PolicyContract.audit(
      implementation_path: implementation, contract_path: contract,
      target: "DocumentPolicy.allowed?", contract_target: "DocumentPolicyContract.allowed?",
      field_mapping: mapping, snapshot_fields: invalid_snapshot_types
    )
    assert_equal "UNKNOWN", snapshot_type_mismatch["status"], snapshot_type_mismatch.inspect
    assert_equal "POLICY_FIELD_TYPES_MISMATCH", snapshot_type_mismatch["reason_code"]

    Dir.mktmpdir("rubyvow-t12-contract-mutant") do |directory|
      changed_contract = File.join(directory, "document_policy.rbv")
      contract_bytes = File.binread(contract)
      changed = contract_bytes.gsub("same_tenant && (admin || owner)", "admin || (same_tenant && owner)")
      refute_equal contract_bytes, changed
      File.binwrite(changed_contract, changed)
      mismatched_contract = RubyVow::Rails::PolicyContract.audit(
        implementation_path: implementation, contract_path: changed_contract,
        target: "DocumentPolicy.allowed?", contract_target: "DocumentPolicyContract.allowed?",
        field_mapping: mapping, snapshot_fields: snapshot_fields
      )
      assert_equal "REJECTED", mismatched_contract["status"], mismatched_contract.inspect
      assert_equal "POLICY_SOURCE_CONTRACT_MISMATCH", mismatched_contract["reason_code"]

      optional_source = File.join(directory, "optional_policy.rb")
      File.write(optional_source, File.read(implementation).sub(
        "def self.allowed?(actor, document)", "def self.allowed?(actor, document = nil)"
      ))
      optional = RubyVow::Rails::PolicyContract.audit(
        implementation_path: optional_source, contract_path: contract,
        target: "DocumentPolicy.allowed?", contract_target: "DocumentPolicyContract.allowed?",
        field_mapping: mapping, snapshot_fields: snapshot_fields
      )
      assert_equal "UNKNOWN", optional["status"], optional.inspect
      assert_equal "POLICY_TARGET_AMBIGUOUS_OR_DYNAMIC", optional["reason_code"]

      nested_source = File.join(directory, "nested_policy.rb")
      nested_body = File.read(implementation).sub(
        "  def self.allowed?(actor, document)", "  if true\n    def self.allowed?(actor, document)"
      ).sub("  end\nend\n", "    end\n  end\nend\n")
      File.write(nested_source, nested_body)
      nested = RubyVow::Rails::PolicyContract.audit(
        implementation_path: nested_source, contract_path: contract,
        target: "DocumentPolicy.allowed?", contract_target: "DocumentPolicyContract.allowed?",
        field_mapping: mapping, snapshot_fields: snapshot_fields
      )
      assert_equal "UNKNOWN", nested["status"], nested.inspect
      assert_equal "POLICY_TARGET_AMBIGUOUS_OR_DYNAMIC", nested["reason_code"]

      dynamic_source = File.join(directory, "dynamic_policy.rb")
      File.write(dynamic_source, <<~RUBY)
        class DocumentPolicy
          define_singleton_method(:allowed?) do |actor, document|
            actor.tenant_id == document.tenant_id && (actor.admin || actor.id == document.owner_id)
          end
        end
      RUBY
      dynamic = RubyVow::Rails::PolicyContract.audit(
        implementation_path: dynamic_source, contract_path: contract,
        target: "DocumentPolicy.allowed?", contract_target: "DocumentPolicyContract.allowed?",
        field_mapping: mapping, snapshot_fields: snapshot_fields
      )
      assert_equal "UNKNOWN", dynamic["status"], dynamic.inspect
      assert_equal "POLICY_TARGET_AMBIGUOUS_OR_DYNAMIC", dynamic["reason_code"]
    end
  end

  def test_real_rails_migration_gem_contract_reload_rspec_and_rack_counterexample
    ruby = ENV["RUBYVOW_RUBY"]
    skip "set RUBYVOW_RUBY to the isolated Ruby with Rails/sqlite3/RSpec" unless ruby && File.file?(ruby)
    probe, _probe_error, probe_status = Open3.capture3(ruby, "-e", "require 'rails'; require 'sqlite3'; require 'rspec/core'")
    skip "configured Ruby lacks Rails/sqlite3/RSpec: #{probe}" unless probe_status.success?

    z3 = ENV["RUBYVOW_Z3"]
    unless z3 && File.file?(z3)
      z3 = File.expand_path("../../../../work/z3_solver/z3_solver-5.3.3.0.data/data/bin/z3.exe", __dir__)
    end
    skip "explicit RUBYVOW_Z3 is unavailable" unless File.file?(z3)

    Dir.mktmpdir("rubyvow-t12-rails") do |root|
      app_root = File.join(root, "rails-app")
      FileUtils.cp_r(FIXTURE.to_s, app_root)
      gem_path = File.join(root, "rubyvow.gem")
      gem_home = File.join(root, "gem-home")
      Dir.mkdir(gem_home)

      built, build_error, build_status = Open3.capture3(
        ruby, "-S", "gem", "build", "rubyvow.gemspec", "--output", gem_path,
        chdir: PROJECT_ROOT.to_s
      )
      assert build_status.success?, "local gem build failed: #{build_error}\n#{built}"
      installed, install_error, install_status = Open3.capture3(
        ruby, "-S", "gem", "install", "--local", "--ignore-dependencies", "--no-document",
        "--install-dir", gem_home, gem_path
      )
      assert install_status.success?, "isolated gem install failed: #{install_error}\n#{installed}"

      base_gem_path, path_status = Open3.capture2(ruby, "-e", "puts Gem.path.join(File::PATH_SEPARATOR)")
      assert path_status.success?
      env = { "RAILS_ENV" => "test", "RUBYVOW_Z3" => z3, "RUBYOPT" => nil, "GEM_HOME" => gem_home,
              "GEM_PATH" => [gem_home, base_gem_path.strip].join(File::PATH_SEPARATOR) }
      repaired_policy = ENV["RUBYVOW_T40_REPAIRED_POLICY"]
      env["RUBYVOW_T40_REPAIRED_POLICY"] = repaired_policy if repaired_policy && !repaired_policy.empty?
      harness_path = File.join(root, "t12-rails-harness.rb")
      File.write(harness_path, RAILS_HARNESS)
      stdout, stderr, status = Open3.capture3(env, ruby, harness_path, app_root, gem_home,
                                              File.join(app_root, "specs/document_policy.rbv"),
                                              File.join(app_root, "spec/document_policy_spec.rb"),
                                              PROJECT_ROOT.join("test/fixtures/document_policy_conformance.json").to_s,
                                              base_gem_path.strip)
      assert status.success?, "isolated Rails policy app failed (#{status.exitstatus}): #{stderr}\n#{stdout}"
      assert_includes stdout, "BASELINE=403:pending GEM=403:pending CONTRACT=403:pending RELOAD=403"
      assert_includes stdout, "POLICY_SOURCE=SOURCE_BOUND POLICY_BINDING="
      assert_includes stdout, "MUTANT=204:approved DENIED_UPDATES=0 MUTANT_UPDATES=1 CONTRACT_CHECK=SMT_VALID LEAN=VALID Z3=UNSAT BOOL_ROWS=8 INVERTED=REFUTED RSpec=PASS"
      assert_includes stdout, "GEM_REMOVED=403:pending GEMSPEC=ABSENT"
      observation_line = stdout.lines.find { |line| line.start_with?("SCENARIO_C_OBSERVATION=") }
      refute_nil observation_line, "T12 omitted scenario C service/network observations"
      observation = JSON.parse(observation_line.delete_prefix("SCENARIO_C_OBSERVATION="))
      assert_equal({ "baseline" => 0, "installed" => 0, "removed" => 0 },
        observation.fetch("service_start_counts"))
      assert_equal({ "baseline" => 0, "installed" => 0, "removed" => 0 },
        observation.fetch("outbound_attempt_counts"))
      assert_operator observation.fetch("verifier_process_starts").length, :>, 0
      refute_empty observation.fetch("limitations")
      if repaired_policy && !repaired_policy.empty?
        assert_includes stdout, "T40_REPAIRED_POLICY_LOADED=#{Digest::SHA256.file(repaired_policy).hexdigest}"
        assert_includes stdout, "T40_REPAIRED_RACK=8:PASS"
        assert_includes stdout, "T40_PHASE=language BOOL_ROWS=8"
      end
      required_markers = [
        "RUBYVOW_LOAD_AUDIT=PASS",
        "BASELINE=403:pending GEM=403:pending CONTRACT=403:pending RELOAD=403",
        "POLICY_SOURCE=SOURCE_BOUND POLICY_BINDING=",
        "MUTANT=204:approved DENIED_UPDATES=0 MUTANT_UPDATES=1 CONTRACT_CHECK=SMT_VALID LEAN=VALID Z3=UNSAT BOOL_ROWS=8 INVERTED=REFUTED RSpec=PASS",
        "GEM_REMOVED=403:pending GEMSPEC=ABSENT",
        "SCENARIO_C_OBSERVATION="
      ]
      required_markers.each do |marker|
        evidence_line = stdout.lines.find { |line| line.include?(marker) }
        refute_nil evidence_line, "T12 omitted nested scenario evidence: #{marker}"
        if marker == "SCENARIO_C_OBSERVATION="
          # This marker is consumed by the T40 evidence validator, which
          # requires the original machine-readable marker at column zero.
          puts evidence_line.strip
        else
          puts "E2E_CHILD=T12 #{evidence_line.strip}"
        end
      end
      if repaired_policy && !repaired_policy.empty?
        ["T40_REPAIRED_POLICY_LOADED=", "T40_REPAIRED_RACK=8:PASS", "T40_PHASE=language BOOL_ROWS=8"].each do |marker|
          evidence_line = stdout.lines.find { |line| line.include?(marker) }
          refute_nil evidence_line, "T12 omitted repaired-policy evidence: #{marker}"
          puts "E2E_CHILD=T12 #{evidence_line.strip}"
        end
      end
    end
  end
end
