# Plan, ledger, and CI validation

`work/spec-traceability.json` records the acceptance criteria and requirement mapping for all 43 V milestones and 54 T tests. `work/generate-plan.rb` preserves existing states and evidence while rebuilding `work/plan.json`, then refreshes the non-TODO state snapshot in `WORK_LEDGER.md`.

Run the local structural/evidence guard with:

```sh
ruby bin/plan-check --root . --format json
```

It rejects missing, extra, or duplicate IDs; unknown, duplicated, self, or cyclic dependencies; missing requirement mappings or acceptance criteria; invalid states; a `DONE` item whose dependencies are incomplete or whose evidence lacks a repository-contained path, matching digest, successful command, and matching nonzero obligation counts; and any mismatch between plan states and the ledger snapshot. Its valid report includes SHA-256 digests for the plan, traceability map, and ledger. It does not run the plan's candidate commands or convert a test pass into proof status.

The workflow at `.github/workflows/plan-evidence-check.yml` triggers only on `pull_request`. It requests read-only contents permission, checks out the base implementation and candidate tree separately, and invokes the plan checker from the base checkout. The candidate tree is parsed and hashed as data; candidate scripts, tests, and build commands are not run. The workflow uses no secrets, `pull_request_target`, manual dispatch, approval mutation, or deploy step.

This workflow is a CI scaffold, not a trusted promotion boundary. On a repository where pull requests can edit workflow files, a pull request may weaken this workflow before its check runs. A genuine independent checker requires repository administration to protect the checker workflow on the trusted base, configure it as a required check, restrict changes to that workflow and its pinned actions, and provide an independently controlled approval process. Those repository settings and external approvals are not created here. No checker job may grant approval merely because a candidate report says it is trusted.

The separate `.github/workflows/trusted-checker-t48-t54.yml` job follows the same unprivileged model for proof-closure and soundness controls. Its entrypoint and test code come from the recorded base checkout; it treats candidate files as hashed data and never executes candidate code. See [trusted-checker-job.md](integration/trusted-checker-job.md) for path checks, test behavior, and the remaining repository-protection requirements.
