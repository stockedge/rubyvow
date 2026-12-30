# Resume state

- Target: 2.0; T01 is VERIFYING and other V00–V42/T02–T54 items remain TODO until their evidence is recorded and reviewed.
- Last reproducible checks: T01–T11, T13–T15 conformance plus CLI/core/integration run with the explicit Z3 and pinned clean RubyLemma checkout settings; final aggregate and clean replay still need rerunning after the added conformance files. Local gem build/install passed before the latest conformance additions.
- Next: complete V00 environment and reuse audit, then replace milestone placeholder commands with their concrete suite commands as gates land.
- Blockers: core emits no independently checked full-proof envelope yet. The soundness and full-language gates remain unsupported. Clean replay reruns all landed test suites and identifies remaining unsupported gates.
