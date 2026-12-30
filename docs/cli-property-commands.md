# Property and synthesis commands

These commands accept UTF-8 JSON files and emit JSON with `--format json`. They evaluate RubyVow's expression grammar, not arbitrary Ruby code.

## Seeded property testing

`pbt` samples integer and Boolean generators with a fixed seed. It records the seed, run limit, number generated, rejected count, original failing input, and a smaller failing input when it can find one.

```json
{
  "property": "x >= 0",
  "generators": { "x": { "type": "integer", "min": -40, "max": 40 } },
  "seed": 17,
  "runs": 200
}
```

The seed can be supplied on the command line with `--seed`; `--runs` overrides the manifest limit. Integer bounds are inclusive. Boolean generators use both `true` and `false`. A generated counterexample returns `REFUTED` and exit 1. A run with no counterexample returns `TESTED` and exit 0. Neither status is a proof.

`counterexample REPORT.json` checks the report's property digest and re-evaluates its recorded shrunk input. It returns `REFUTED` only when that same expression fails on the recorded input. It does not certify that the input is globally minimal.

## Finite model checking

`model-check` enumerates every state in the declared integer ranges, up to 100,000 combinations. A clean enumeration returns `BOUNDED` and exit 3. A failing state returns `REFUTED` and exit 1. The result includes the number of states examined and remains incomplete with respect to inputs outside those ranges. `verify` does not read or consume a model-check result.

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

## Equivalence alias

`prove-equivalent LEFT.rb RIGHT.rb` calls the existing source equivalence checker. `--left-target` and `--right-target` identify the methods; both default to `call`. A solver result can be `SMT_VALID`, a concrete mismatch can be `REFUTED`, and unsupported or unavailable evidence remains `UNKNOWN`. `SMT_VALID` is not `PROVED`.

## Contract report

`report SOURCE` adds one row per parsed contract obligation with its guarantee, status, proof scope, counterexample, assumptions, and dependency IDs. The checker TCB is listed as unproved dependencies; declared contract dependencies are trusted only when the report includes independent proof and explicit trust. Missing external dependency metadata is reported as `NOT_REPORTED`. `report AFTER --before BEFORE` also includes the `spec-diff` result with old/new claims and approval status. This view does not upgrade proof statuses or grant dependency trust.

## Guarded staging

`build --verified --evidence REPORT.json --manifest BUILD.json --output DIR` asks the independent dependency-closure checker to validate a schema-3 proof report and trusted source manifest. It stages a copy only after the checker returns `VALID`; the CLI rechecks each source digest immediately before copying and uses a same-parent staging directory before publishing the final directory name. `UNKNOWN` exits 3, rejected or inconsistent evidence exits 4, and invalid arguments exit 2. The destination must not exist, and its parent directory must already exist. Incomplete reports cannot create an output directory.

## Acceptance status

These commands are available through the executable packaged in the gem. Installed-gem tests exercise the command surface across seeded sampling and shrink/replay, finite search, synthesis, equivalence, source-check aliases, effects, spec diff, report, package install/list/audit, LSP, and guarded build. PBT reports include generator/reject counts; the current generators reject no generated values. A changed contract with no trusted approval returns `UNAPPROVED_CHANGE`. The focused T39 suite passes its command and replay criteria. `build --verified` still requires protected release evidence under the separate T48 gate.
