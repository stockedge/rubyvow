# Property and synthesis commands

These commands accept UTF-8 JSON files and emit JSON with `--format json`. They evaluate RubyVow's expression grammar, not arbitrary Ruby code.

## Seeded property testing

`pbt` samples integer and Boolean generators with a fixed seed. It records the generator definitions, seed, run limit, generated and discarded counts, original failing input, shrunken input, shrink-step count, and concrete replay results for both inputs. The current generator forms have no discard predicate, so the discarded count is zero. Replaying a counterexample validates generator domains and property digest, checks that both inputs fail, then recomputes the deterministic shrink and checks its result and step count.

```json
{
  "property": "x >= 0",
  "generators": { "x": { "type": "integer", "min": -40, "max": 40 } },
  "seed": 17,
  "runs": 200
}
```

The seed can be supplied on the command line with `--seed`; `--runs` overrides the manifest limit. Integer bounds are inclusive. Boolean generators use both `true` and `false`. A generated counterexample returns `REFUTED` and exit 1. A run with no counterexample returns `TESTED` and exit 0. Neither status is a proof.

`counterexample REPORT.json` validates the report's property digest and generator domains, reruns its fixed-seed sample, checks that original and shrunk inputs fail, and recomputes the deterministic shrink. It returns `REFUTED` only when the recorded evidence matches. It does not certify global minimality.

## Finite model checking

`model-check` enumerates states in the declared integer ranges, up to 100,000 combinations, and stops at the first failing state. A clean enumeration returns `BOUNDED` and exit 3 only when `explored == search_limit` and `enumeration_complete` is true. A failing state returns `REFUTED` and exit 1 with the exact states examined through that counterexample. Finite model reports can be replayed with `counterexample`; replay recomputes the bounded enumeration and rejects altered state counts or counterexamples. The result remains incomplete with respect to inputs outside those ranges. `verify` does not read or consume a model-check result.

## Scheduler trace properties

`model-check --property` selects `safety`, `progress`, `conformance`, or `linearizability`. The JSON manifest supplies the corresponding `states` and `forbidden_states`, `events` and positive `max_steps`, `model_trace` and `observed_trace`, or `history`. Missing required fields, an unknown property name, or a conflicting manifest `property` returns `ERROR` with exit 2. A zero-target model returns `UNKNOWN` with exit 3. `REFUTED` returns exit 1; `TESTED` and `BOUNDED` retain their finite-scope meaning, with `BOUNDED` returning exit 3.

```sh
rubyvow model-check order.json --property safety --format json
```

`counterexample --property NAME` replays only a saved `REFUTED` property report against its exact input. Supply a wrapper JSON file containing `input` and `report`; `input` may omit `property` because the CLI option supplies it. A property mismatch or altered input is an input error (exit 2). A reproduced counterexample returns `REPLAYED`, records the reproduced `REFUTED` status, and exits 1. Replay checks the full report and trace against recomputation. For a linearizability counterexample, the CLI also greedily removes calls only when the same modeled violation still replays. The shrink receipt retains the original report digest, operation intervals, and property. This replays the finite history model; it does not run the underlying application implementation.

Progress pairs each request with one later response carrying the same explicit ID; one response cannot discharge multiple requests. Missing IDs and zero request targets remain `UNKNOWN`. Linearizability accepts completed `increment` and `read` operations with integer results, derives real-time precedence from invocation and completion times, and reports its order bound. Incomplete calls, unsupported operations, missing results, and truncated searches remain `UNKNOWN`. Finite checks do not establish claims outside submitted states, events, or history.

## Offline synthesis

`synthesize` accepts examples with consistent input names and Integer or Boolean outputs:

```json
{
  "examples": [
    { "input": { "x": 0 }, "expected": 1 },
    { "input": { "x": 1 }, "expected": 2 }
  ],
  "max_candidates": 1000
}
```

The finite expression grammar can return `UNIQUE_CANDIDATE`, `AMBIGUOUS`, `NO_CANDIDATE`, `SEARCH_LIMIT`, or `UNKNOWN`. Candidates are proposals only. They are never approved automatically and the source is never edited.

`repair` accepts a source string, one old expression, and a complete Boolean truth table. It searches a bounded grammar, selects a deterministic candidate, substitutes it in memory, and replays every row before returning `PROPOSED_REPAIR`:

```json
{
  "source": "class Policy; def self.allowed?(same_tenant:, admin:, owner:); admin || (same_tenant && owner); end; end",
  "old_expression": "admin || (same_tenant && owner)",
  "max_candidates": 20000,
  "examples": [
    { "input": { "same_tenant": false, "admin": false, "owner": false }, "expected": false },
    { "input": { "same_tenant": false, "admin": false, "owner": true }, "expected": false },
    { "input": { "same_tenant": false, "admin": true, "owner": false }, "expected": false },
    { "input": { "same_tenant": false, "admin": true, "owner": true }, "expected": false },
    { "input": { "same_tenant": true, "admin": false, "owner": false }, "expected": false },
    { "input": { "same_tenant": true, "admin": false, "owner": true }, "expected": true },
    { "input": { "same_tenant": true, "admin": true, "owner": false }, "expected": true },
    { "input": { "same_tenant": true, "admin": true, "owner": true }, "expected": true }
  ]
}
```

The table must contain every Boolean input combination. The result includes the proposed source, candidate counts, replayed row count, and source digests. It always reports `approved: false` and `proof_status: NOT_PROVED`; the command does not write files or grant approval. Exit code 3 means the result is a proposal requiring review.

## Equivalence alias

`prove-equivalent LEFT.rb RIGHT.rb` calls the existing source equivalence checker. `--left-target` and `--right-target` identify the methods; both default to `call`. A solver result can be `SMT_VALID`, a concrete mismatch can be `REFUTED`, and unsupported or unavailable evidence remains `UNKNOWN`. `SMT_VALID` is not `PROVED`.

## Contract report

`report SOURCE` adds one row per parsed contract obligation with its guarantee, status, proof scope, counterexample, assumptions, and dependency IDs. The checker TCB is listed as unproved dependencies; declared contract dependencies are trusted only when the report includes independent proof and explicit trust. Missing external dependency metadata is reported as `NOT_REPORTED`. `report AFTER --before BEFORE` also includes the `spec-diff` result with old/new claims and approval status. This view does not upgrade proof statuses or grant dependency trust.

## Guarded staging

`build SOURCE... --output DIR` deterministically writes `.rb` outputs and `rubyvow-map.json` into a new output directory. Ordinary `.rb` files are copied byte for byte. Marked `.rbv` files have supported type/record/exception declarations, verified class fields and invariants, typed method signatures, and static contract lines erased; method bodies and runtime Ruby remain. `.rbv` files select a cumulative language dialect with a leading `# rubyvow: 1`, `1.1`, `1.2`, or `2.0` marker. Syntax from a later dialect is rejected when an earlier dialect is selected, and unknown markers fail closed. These markers select RubyVow syntax and do not identify a product release. Unsupported extension syntax that leaves invalid Ruby is rejected. The map records source/output digests and generated-to-source line locations. The command refuses an existing destination, duplicate output names, invalid erased Ruby, and duplicate constants across input files. It does not verify or authorize a release.

`build --verified --evidence REPORT.json --manifest BUILD.json --output DIR` is the separate release-source staging path. It asks the independent dependency-closure checker to validate a schema-3 proof report and trusted source manifest. It stages a copy only after the checker returns `VALID`; the CLI rechecks each source digest immediately before copying and uses a same-parent staging directory before publishing the final directory name. At the publication boundary it also revalidates a runtime lease for the build handler and statically resolved RubyVow callees; missing targets or changed method identities prevent publication and return `UNKNOWN`. This check does not cover dynamic calls or eliminate a change racing after validation. `UNKNOWN` exits 3, rejected or inconsistent evidence exits 4, and invalid arguments exit 2. The destination must not exist, and its parent directory must already exist. Incomplete reports cannot create an output directory.

## Acceptance status

These commands are available through the executable packaged in the gem. Installed-gem tests exercise the command surface across seeded sampling and shrink/replay, finite search, synthesis, complete-table repair proposals, equivalence, source-check aliases, effects, spec diff, report, package install/list/audit, LSP, and guarded build. PBT reports include generator/reject counts; the current generators reject no generated values. A changed contract with no trusted approval returns `UNAPPROVED_CHANGE`. The focused T39 suite covers its command and replay criteria. `build --verified` still requires protected release evidence under the separate T48 gate.
