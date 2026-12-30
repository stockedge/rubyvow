# Unprivileged independent-checker job

`.github/workflows/trusted-checker-t48-t54.yml` checks out the pull request base at its recorded commit into `trusted/` and the requested head commit into `candidate/`. It runs `trusted/tools/trusted_checker_job.rb` and T48/T54 test files only from the trusted checkout. The entrypoint verifies both checked-out commit IDs, accepts only the exact `GITHUB_WORKSPACE/candidate` directory, rejects symlinks and non-regular files, and places limits on candidate inventory size. It never loads, requires, sources, or runs candidate code. It hashes candidate files as data. Optional candidate evidence and manifest files are bounded JSON inputs; the release gate is called with every trusted approval value explicitly set to `nil`, and any `VALID` response is treated as a job error.

The workflow requests only `contents: read`, uses `pull_request`, disables checkout credential persistence and submodules, and has no secrets, write token permissions, `pull_request_target`, manual trigger, artifact upload, approval mutation, or release step. It pins checkout, Ruby setup, and Lean action revisions. It runs trusted T48 and T54 rejection/mutation controls with Ruby 3.4.13, Prism 2.1.0, Z3, and the trusted checkout's Lean toolchain file. Submitted candidate report/manifest data yields a nonzero `UNKNOWN` or `REJECTED` job result; only the no-report mode can finish as `TESTED`.

For a local smoke run, prepare separate trusted and candidate checkouts and set these variables to their actual commit IDs and workspace:

```powershell
$env:GITHUB_WORKSPACE = 'C:\path\to\job-workspace'
$env:RUBYVOW_TRUSTED_COMMIT = '<base commit id>'
$env:RUBYVOW_CANDIDATE_COMMIT = '<candidate commit id>'
$env:RUBYVOW_LEAN = 'C:\path\to\lean.exe'
$env:RUBYVOW_Z3 = 'C:\path\to\z3.exe'
& 'C:\path\to\ruby.exe' trusted\tools\trusted_checker_job.rb `
  --candidate-root "$env:GITHUB_WORKSPACE\candidate" --suite t48,t54
```

This is an unprivileged CI scaffold, not a release approval authority. A pull request can modify its workflow unless repository rules protect the workflow path. Repository administrators must protect the base workflow and entrypoint, require this check, restrict changes to trusted checker files and pinned actions, and control the base branch. Those settings cannot be applied from this checkout. The job has no protected release key or approval and does not set `RUBYVOW_TRUSTED_*`; promotion remains unavailable. Passing T48/T54 means the trusted finite controls ran, not that the candidate was proof-replayed or that the full soundness theorem was independently established.
