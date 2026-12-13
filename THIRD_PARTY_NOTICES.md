# Third-party notices

This repository is MIT-licensed (LICENSE). Parts of `Collatz/Cycles.lean` are adapted from:

- **justinalick/collatz-m-cycles-101-lean**, https://github.com/justinalick/collatz-m-cycles-101-lean, licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
  - `logSum`: definition taken unchanged from `Collatz/LogTwoThreeBounds.lean`.
  - `farey_den_bound`: proof adapted from `Collatz/FareyCertificate.lean`; we changed it from integers to natural numbers and renamed the hypotheses.

Those adapted portions remain under the Apache License 2.0. The method of certifying log 2 and log 3 with Mathlib's `Real.abs_log_sub_add_sum_range_le` and kernel arithmetic follows the same file; the proofs in this repository were written separately.
