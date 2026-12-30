# RubyVow

RubyVow 2.0.0 is an early, fail closed Ruby contract checker. It currently exposes a gem and command line shell, schema 3 evidence validation, and a resumable milestone ledger. It does not claim RubyVow 2.0 technical completion.

The gem requires Ruby 3.3 or later, where Prism is available as a default gem.

## Install locally

```sh
gem build rubyvow.gemspec
gem install --local rubyvow-2.0.0.gem --install-dir work/gem-home
```

## Commands

```sh
bin/rubyvow check path/to/file.rb --format json
bin/rubyvow spec-diff old.rbv new.rbv --format json
bin/agent-status --format json
bin/agent-next --target 2.0
bin/acceptance --all --target 2.0 --output artifacts/final.json
bin/replay-evidence --input artifacts/final.json --clean
```

Solver-backed suites use `RUBYVOW_Z3` when explicitly set in the environment. RubyLemma conformance uses `RUBYLEMMA_ROOT` only when explicitly set; the checkout must match the pinned revision and have a clean worktree. The runner does not search for binaries or checkouts on the user's behalf.

Exit values follow RV12: 0 means the requested proof gate passed, 1 means a checked violation, 2 means bad input/configuration, 3 means unknown/unsupported/stale/incomplete, and 4 means an internal inconsistency. Empty targets and incomplete evidence cannot pass. `PROVED` requires independent checker provenance, Lean kernel checking, no assumptions, and complete obligation coverage. SMT solver output alone is `SMT_VALID`, never `PROVED`.

## Current scope

The Ruby source parser and soundness kernel are incomplete. Acceptance suites that have not been implemented report `UNSUPPORTED`, exit 3, and are not counted as successful. `cli`, `core`, `integration`, and any landed `TNN` conformance suite run concrete Ruby tests and report `TESTED`; these results never become proof status. A clean replay reruns supported suites before checking completeness. Final proof replay also requires an independent source inventory, exact source/report digests, an independently checked proof report for every source, and complete suite evidence. The implemented boundary checks cover empty obligations, missing evidence, SMT-only claims, producer promotion, counterexamples, omitted/duplicated targets and claims, and incomplete ledger evidence.

Acceptance totals separate observed test cases from unexecuted gates. T01–T54 each count as one planned but unexecuted test while their suites remain unsupported. Named suites without an implemented test harness count as unexecuted suite gates; their test counts are unknown and are not invented.

Acceptance reports and evidence are generated locally under `artifacts/` by the commands above. Report writes use an exclusive lock and same-directory atomic rename. Reports include a fresh repository source inventory, its digest, the current plan digest, and a digest for each executed suite log. Replay verifies those values against the current checkout even when the report is incomplete; clean replay also reruns every landed suite. These generated files are ignored by Git because they contain machine-specific digests and run details. The latest local report is incomplete until unsupported gates are implemented.
