# CRuby differential property tests

`RubyVow::Soundness::DifferentialPBT` generates small integer and Boolean expressions from a closed grammar. It evaluates each source expression in a child process running the configured CRuby executable and compares the result with the separately parsed RubyVow IR candidate. Reports retain the seed, CRuby executable and version, generated samples, execution and duplicate counts, mismatches, and finite-test scope.

The soundness suite runs three fresh seeds with 1,000 generated expressions each. These results are finite differential tests; they do not prove semantic preservation or authorize a verification status. Generated expressions currently avoid operations that raise, so exception-path differential generation remains outside this runner.

When a source result is `false` while its IR candidate is `true`, the runner records a false-success witness. It greedily shrinks the integer inputs while preserving that exact outcome pair, then replays the original and minimized expression in CRuby and the IR evaluator. The replay checks the evidence digest, minimized input, shrink-step count, and both observed values. The report remains incomplete and is never read by the protected T54 receipt gate.

Run the local finite controls with:

```sh
RUBYVOW_RUBY=/path/to/ruby bin/acceptance --suite soundness
```

This local suite does not satisfy T54. T54 still requires its externally pinned receipt, exact checkout inventory, independent environment replay, and approval.
