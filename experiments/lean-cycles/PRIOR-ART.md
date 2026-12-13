# Prior art for a Lean cycle-length bound (searched 14 Dec 2026)

Scope: machine-checked lower bounds on the length of a nontrivial positive cycle of the shortcut map
`T(x) = x/2` (even), `(3x+1)/2` (odd), and the tools they need. Repositories were read on GitHub, not
rebuilt, unless stated. "Sorry-free" is the authors' claim.

## Summary

- **The headline result of `Collatz/Cycles.lean` [F1] is not new.** `0thernes/collatz-conjecture`
  already proves, from "every n <= 2^71 reaches 1", that a nontrivial cycle has at least 72,057,431,991 odd
  points and length at least 114,208,327,604. It also proves the 2^72 version (137,528,045,312 /
  217,976,794,617). It uses integer power certificates, works over `Int`, and is not tied to our
  `Collatz.Statements` definitions.
- **The pieces exist separately** in Apache-2.0 Lean code by J. Alick: cycle product, Farey bound and a
  50-digit enclosure of log2 3. The enclosure uses the same Mathlib series and `decide +kernel` method
  that `Cycles.lean` uses for log 2 and log 3.
- **The canonical statement is still `sorry`.** Google DeepMind's `formal-conjectures` states
  `le_period_collatzShortcut` (period >= 217,976,794,617) with no hypotheses and a `sorry` proof. Its
  docstring credits "Eliahou's continued-fraction method at Bařina's 2^71". **That attribution is
  inaccurate.** At 2^71 the method gives only 114,208,327,604 (see PLAN.md). The value 217,976,794,617
  needs Hercher's Corollary 29 or a verified range of at least 3781·2^60. The project's
  `research/logic/problem.md:31` and `claims.md:72` repeat the attribution; claim C08 states it
  correctly.
- **Not found:** any Isabelle/AFP or Coq formalization of a Collatz cycle-length bound, and any Lean
  formalization of N13's windowed count.

## Mathlib (rev 0df444a360eaa60ab8c11dca51a86af692955474, the rev pinned in lakefile.toml)

### Bounds on logarithms

These are in `Mathlib/Analysis/Complex/ExponentialBounds.lean`. All are **10 digits**, far short of the
29 we need:

| Lemma | Statement |
|---|---|
| `Real.log_two_near_10` | `|log 2 - 287209/414355| ≤ 1/10^10` |
| `Real.log_two_gt_d9`, `Real.log_two_lt_d9` | `0.6931471803 < log 2 < 0.6931471808` |
| `Real.log_three_near_10` | `|log 3 - 109861228867/10^11| ≤ 1/10^10` |
| `Real.log_three_gt_d9`, `Real.log_three_lt_d9` | the matching 10-digit bounds for `log 3` |
| `Real.log_five_near_10` | the same for `log 5` |
| `Real.exp_one_near_20` | 20 digits of `e`; nothing comparable exists for `log` |

### Series with explicit remainder

These are in `Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean`:

- `Real.abs_log_sub_add_sum_range_le` (line 217):
  `|∑_{i<n} x^(i+1)/(i+1) + log(1-x)| ≤ |x|^(n+1)/(1-|x|)`. This is the lemma `Cycles.lean` uses.
- `Real.hasSum_pow_div_log_of_abs_lt_one`.
- `Real.hasSum_log_sub_log_of_abs_lt_one` (line 375): the atanh series.
- `Real.hasSum_log_one_add_inv` (line 396).
- `Real.hasSum_log_one_add`.

### Diophantine approximation and continued fractions

These are in `Mathlib/NumberTheory/DiophantineApproximation/Basic.lean`:

- Legendre's theorem: `Real.exists_rat_eq_convergent` (line 538), which says
  `|ξ - q| < 1/(2 q.den^2) → ∃ n, q = ξ.convergent n`. A version for a hypothesis structure is
  `Real.exists_rat_eq_convergent'`.
- The convergents themselves: `Real.convergent` (line 323).
- Dirichlet-type results: `Real.exists_int_int_abs_mul_sub_le`, `Real.exists_nat_abs_mul_sub_round_le`,
  `Real.exists_rat_abs_sub_le_and_den_le` and `Real.exists_rat_abs_sub_lt_and_lt_of_irrational`.
- The general theory of continued fractions is in `Mathlib/Algebra/ContinuedFractions/`
  (`GenContFract`: Basic, Computation, ContinuantsRecurrence, ConvergentsEquiv, Determinant, ...).

**None of these is needed.** The Farey determinant argument (lemma D1, five lines) replaces continued
fractions, because we only need fractions on one side of a fixed bracket.

### Other gaps

- No irrationality lemma for `log₂ 3` was found, and none is needed: every comparison is a strict
  certified inequality.
- There is no Collatz material in `Mathlib`, `Archive` or `Counterexamples` (grep).

## Lean projects

### Statements only (`sorry` proofs)

- **google-deepmind/formal-conjectures**, `FormalConjectures/Wikipedia/CollatzConjecture.lean`. It
  contains:
  - `le_period_collatzShortcut (n) (hn : 2 < n) (p) (hp : 0 < p) (hcycle : collatzShortcut^[p] n = n) : 217976794617 ≤ p`,
    proved by `sorry`, with the attribution problem described above;
  - `IsMCycle`, the same shape as ours;
  - `not_isMCycle_of_le_91_of_barina`;
  - `diophantine_terminal`, a linear-form bound for `K ≥ 2.4·10^27` that points to a Palomar registry
    proof.

  The statements of `Cycles.lean` [F1-F6] use the same shape `2 < n`, `0 < p`, `T₁^[p] n = n`.
- **google-research/google-research**, `collatz_mcycles/lean4/CollatzMCycles/Spec.lean`, repeats the
  same statements with `sorry`. `WitnessData.lean` lists the Farey quadruples
  `⟨114208327604, 72057431991, 103768467013, 65470613321⟩` and
  `⟨217976794617, 137528045312, 1193652440098, 753110839881⟩`. These are our brackets A and C.

### Proved results

- **0thernes/collatz-conjecture**, `lean/CollatzLean/CollatzContFrac.lean`. The files carry SPDX MIT
  headers; GitHub reports the repository licence as Apache-2.0. It contains:
  - `cf_best_upper_approx`, a Farey lemma;
  - interval exponentiation certificates `3^n ≤ m·2^e` with 128-bit mantissas (`cf_pow3_up_sound`),
    checked by `decide +kernel`;
  - `collatz_nontrivial_cycle_odd_steps_ge_of_barina`: from 2^71, K >= 72,057,431,991 and
    L >= 114,208,327,604;
  - `thm_collatz_future_2pow72_phase_transition`: from 2^72, 137,528,045,312 / 217,976,794,617;
  - the 2^40 bound (Eliahou's 17,087,915) and the 2^60 bound;
  - `thm_collatz_unconditional_one_circuit_ge_890B`, Steiner-type one-circuit bounds.

  The same code is vendored in **0thernes/HumanLean** (`claims/collatz-cycle-bound`, Apache-2.0).
- **justinalick/collatz-m-cycles-101-lean** (Apache-2.0, Lean v4.35.0-rc3):
  - `Collatz/Cycles.lean`: `cycle_product`, `cycle_bounds` (`3^K < 2^p ≤ (3+1/m)^K`) and
    `cycle_bounds_of_verified`;
  - `FareyCertificate.lean`: `farey_den_bound`, the same as our D1;
  - `LogTwoThreeBounds.lean`: `log₂ 3` to width 10^-50 using `Real.abs_log_sub_add_sum_range_le` and
    `decide +kernel`;
  - `SharpCycleBound.lean`;
  - `Steiner.lean`: circuits with k, l < 80;
  - Hercher's m <= 91 in full and a new m <= 101, both from the hypotheses Bařina 2^71 and `RhinBound`
    (Rhin's irrationality measure, via Simons–de Weger Lemma 12).

  Its `T` is our `T₁`.
- **LeeMarshall1113/collatz-m-cycles** (Apache-2.0) is a continuation that claims m <= 111. It adds
  `LogTwoThreeBounds80/215.lean` (log₂ 3 to 215 digits) and a `Gelfond/` development.
- **tangentproofs/eliahou-collatz-bounds** (MIT, Lean v4.28.0, built with Harmonic's Aristotle)
  formalizes Eliahou's Theorem 1.1 in linear form at 2^40: length >= 17,087,915. Power comparisons use
  `norm_num`. An open issue there notes the bridge from `Card Ω` to the indexed cycle.
- **visvirial/collatz-conjecture-lean** has `Collatz/Log23Chain.lean`: 256-bit certified bounds on
  `2^x/3^y` along the Stern–Brocot path of `log₂ 3` up to `y ≤ 2.4·10^12`, with no large power
  evaluated. `Cycle40.lean` gives m-cycle and circuit bounds from a 2^40 verification proved in that
  repository. `LeanPool/lean-pool` `Collatz/CycleBound.lean` (same author) uses the convergents
  176251/111202 and 301994/190537.
- Other repositories:
  - `EvanOman/collatz-lean`: claims length >= 492,531 unconditionally; README only.
  - `ericmerle3789/collatz-nocycle-lean4`: k <= 1322 under a `BakerSeparation` hypothesis.
  - `PhilNorfleet/Hercher2023_lean`: Hercher's m <= 82, partial, cited by Alick.

## Literature checks

- **Hercher, J. Integer Seq. 26 (2023), Art. 23.3.5, Corollary 29**, read in the PDF: "If X0 ≥ 1536·2^60
  = 3·2^69 then every nontrivial cycle contains at least K > 1.375·10^11 odd numbers." It comes from a
  computer search (a C++ program tracking residues mod powers of two) and was not re-run. Our
  hypothesis `HercherCor29` (`137500000000 ≤ K`) is slightly weaker than this.
- **Steiner 1977 (one-cycles):** in Lean there are only bounded versions: Alick's `steiner_search`
  (k, l < 80) and 0thernes' one-circuit bound. Neither covers Steiner's full theorem.
- **Simons–de Weger (2005), m-cycles:** the Lean projects that use it take Rhin's measure as a hypothesis
  (`RhinBound`). `formal-conjectures`' `diophantine_terminal` points to a Mathlib-only proof in the
  Palomar registry, which I did not check.
- **Isabelle/Coq:** GitHub code search and a web search found only toy Collatz functions (Isabelle HOL
  examples, Koika) and an unrelated Coq "framework". There is no cycle-length bound.
