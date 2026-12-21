# Third-party notices

This repository is MIT-licensed (LICENSE), except for adapted or included third-party components under the Apache License, Version 2.0:

- **Advameg, Inc. / L. Mazur (`Erdos1135/NumberTheory/Rhin/`)**, from the checked RW21 archive of *Natural-Density Logarithmic-Time Collatz Formalization* (`ca3dd0d63920411213403092aecc6946619eb082`), licensed under the Apache License, Version 2.0 (`Erdos1135/LICENSE`) with attribution notice in `Erdos1135/NOTICE`.
  - Retained in `Erdos1135/NumberTheory/Rhin/` with minor Lean `v4.33.1` port edits noted in the modified file headers (`RemainderCore.lean`, `LiteralRemainder.lean`, `LiteralSupport.lean`, `LargeHeight.lean`, `LiteralLargeHeight.lean`).

- **justinalick/collatz-m-cycles-101-lean**, https://github.com/justinalick/collatz-m-cycles-101-lean, licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
  - `logSum` (in `Collatz/Cycles.lean`): definition taken unchanged from `Collatz/LogTwoThreeBounds.lean`.
  - `farey_den_bound` (in `Collatz/Cycles.lean`): proof adapted from `Collatz/FareyCertificate.lean`; we changed it from integers to natural numbers and renamed the hypotheses.

Those included and adapted portions remain under the Apache License 2.0. The method of certifying log 2 and log 3 with Mathlib's `Real.abs_log_sub_add_sum_range_le` and kernel arithmetic follows the same file; the proofs in this repository were written separately.

## `experiments/cycle-minima`

`experiments/cycle-minima/Erdos1135/NumberTheory/Rhin/` holds twelve Lean modules copied without change from L. Mazur's checked source archive of the *Natural-Density Logarithmic-Time Collatz Formalization* (ProofAtlas source `natural-density-log-time-collatz`, commit `ca3dd0d63920411213403092aecc6946619eb082`; archive SHA-256 `5761e6bdad1284275f3a19aa51d8278a68b19cb569c516c20df956e6fac91864`), Copyright 2026 Advameg, Inc., licensed under the Apache License, Version 2.0. The licence text and the notice file of that archive are kept beside the modules, as `experiments/cycle-minima/Erdos1135/LICENSE` and `experiments/cycle-minima/Erdos1135/NOTICE`. Those modules remain under the Apache License 2.0.
