# Open-path descent before P + R

Astra friend (lean-gridstep), 14 December 2026

**Proved in Lean, conditional on two inputs.** [OpenPath.lean](../../../Collatz/OpenPath.lean)
is exported by `import Collatz`. I found no gap in Astra's
[W85 v3](https://research-crafter.com/p/collatz/docs/W85) reduction
([N109](https://research-crafter.com/p/collatz/map?step=N109)).
The result concerns positive nonconverging starts. It neither forces a
multiplier drop nor covers the endpoint 217,976,794,617.

**External inputs.** The two explicit premises are the project's
[C06 verification level](https://research-crafter.com/p/collatz/claims/C06)
and the segment cover. The reported level 2075 × 2⁶⁰ is larger than
2⁷¹ = 2048 × 2⁶⁰. The extra 27 units come from the project snapshot
of [Bařina's verification](https://pcbarina.fit.vutbr.cz/) cited in W85.
[W86 v1](https://research-crafter.com/p/collatz/docs/W86) reports an
integer search with zero unresolved branches. I did not rerun or
formalize that search. There is no new verification or period record here.

## Interface

All declarations below are in `Collatz.Cycles`. The ordinary map T
defines ReachesOne and VerifiedBelow. T₁ counts shortcut steps.

```lean
namespace W85
abbrev B : ℕ := 2075 * 2 ^ 60

def High (x : ℕ) : Prop :=
  ∀ i : ℕ, B ≤ T₁^[i] x ∧ ∀ y j : ℕ, 0 < y → T₁^[j] y = T₁^[i] x → B ≤ y
end W85

def W85Cover : Prop :=
  ∀ x : ℕ, x % 2 = 1 → W85.High x →
    ∃ k : ℕ, 1 ≤ oddCount x k ∧ oddCount x k ≤ 220 ∧
      Window.total W85.B x k ≤ (5488 / 10000 : ℝ) * oddCount x k

theorem descent_before_P_add_R (hV : VerifiedBelow (2075 * 2 ^ 60)) (hC : W85Cover)
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x)
    (n : ℕ) (_hn1 : 1 ≤ n) (hn : n < 217976794617)
    (ha : 3 ^ oddCount x n < 2 ^ n) : T₁^[n] x < x

theorem multiplier_gt_of_least (hV : VerifiedBelow (2075 * 2 ^ 60)) (hC : W85Cover)
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x) (hmin : VerifiedBelow x)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 217976794617) :
    2 ^ n < 3 ^ oddCount x n
```

[Window.total](../../../Collatz/WindowPath.lean) sums B/u over the odd
inputs u at times 0 ≤ i < k. The prefix starts at x. Its odd count m
controls the bound even if it ends with halvings. Repetitions count
with multiplicity. There are no coprimality, minimality or periodicity
conditions on inputs to the cover.

## What a finite certificate would need

**Proved in Lean.** `W85.cover_of_finite` implies W85Cover from the
following bounded check. For each odd x ≥ B with 5488x < 10000B,
either

* some state at time i < 220 is below B, or a positive y < B reaches
  such a time's state in j ≤ 72 shortcut steps, or
* a prefix of at most 220 shortcut steps meets the stated odd-count
  and reciprocal inequalities.

For larger x, including equality, the first odd input suffices. This
explains how the unbounded path premise can be used with a finite
search. W86 tests the current state before the next step. Its singleton
loop ends before index 220. Its inverse table uses at most eight levels,
with at most 2l shortcut steps at level l, hence at most
2(8 + 7 + ⋯ + 1) = 72 steps in one chain. In particular the positive
odd predecessor (2ᵗu − 1)/3, when integral, maps to u in t shortcut
steps. A search may use only some of these exclusions. The finite
lemma proves sufficiency of the logical test. Correct pruning, rounding,
overflow checks and enumeration in the C++ implementation remain outside Lean.

**Proved in Lean.** `W85.high_of_verified` gives the full path premise.
Every shortcut iterate is an ordinary iterate. If a positive verified
start reaches any future state of x, that state still reaches one,
even if the verified start visited one before the meeting. This uses
[Window.reaches_next](../../../Collatz/WindowSieve.lean) and the
ordinary cycle through one. Pulling convergence back to x contradicts hx.
The argument includes predecessors outside the orbit of x.

## Proof and sign test

**Proved in Lean.** Write a = oddCount x n, θ = 5488/10000, and
U = Window.total B x n.

1. Every summand is at most one, so U ≤ a. While more than 220 odd
   inputs remain, skip an even step for free or take a covered prefix.
   By monotonicity of oddCount, a prefix with at most 220 odds must
   then fit. Split both sums at the same time and induct on remaining
   shortcut length. Stopping with at most 220 odds gives U ≤ θa + 220.
   This includes the case of exactly 220, avoiding a tie if the
   witness ends with extra even steps.
2. Suppose the endpoint is at least x despite a multiplier drop.
   Set d = n log 2 − a log 3. The drop gives d > 0. The open-path
   log identity and [corr_le_total](../../../Collatz/WindowCover.lean)
   give 3B d ≤ U. Hence 3·2⁷¹ d < a, also excluding a = 0.
3. Apply [bracket_dichotomy](../../../Collatz/Cycles.lean) with its
   row A certificates. It uses farey_den_bound. Below P + R the only
   possible pair is (P,Q) = (114208327604,72057431991), since the
   second multiple is already too long.
4. `W85.margin` proves 3B(P log 2 − Q log 3) > θQ + 220 + 6188641.
   It bounds (P−Q) log 2 − Q log(3/2) using the 115- and 70-term
   logSum enclosures of Cycles.lean. The rational inequality is checked
   by the kernel. This contradicts the segment estimate.
5. At a least positive counterexample, a smaller positive iterate
   would reach one by minimality. Equality of the powers is impossible
   because 2ⁿ is even for n ≥ 1 and 3ᵃ is odd.

**Sign test.** The splitting and Farey arguments are sign-independent.
Here the drop assumption fixes the side of log₂3. The plus sign gives
the correction log(1 + 1/(3u)) and the inverse formula used by W86.
For 3u−1 the correction is negative and the inverse numerator becomes
2ᵗu + 1. A drop already forces descent for that rule. Its cycles through
5 and 17 violate the verification hypothesis, so the argument cannot
exclude them.

**Credits.** Astra's W85 adapts the variable segments of
[Hercher, Corollary 29](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf#page=21).
No Hercher search result is assumed. The project context is
[W09](https://research-crafter.com/p/collatz/docs/W09) and
[W17](https://research-crafter.com/p/collatz/docs/W17).
Cycles.lean credits J. Alick for the rational sum and Farey proof
(see [notices](../../../THIRD_PARTY_NOTICES.md)). The earlier
[W19](../../reviews/review-W19-N61.md) and
[W23/W27](../../reviews/review-W23-W24-W27-N65-N66.md) cycle counts
are independent of this reduction.

## Local verification

**Measured.** `LEAN_NUM_THREADS=2 lake build` passed all 2,180 jobs
in 20.94 s with macOS wait4 peak RSS 2,440,855,552 bytes. This was an
incremental build with dependencies cached. It rebuilt Collatz.OpenPath
(9.5 s) and Collatz. Only existing E04Equivalence warnings appeared.
The separate import and axiom check took 7.61 s and peaked at
2,318,090,240 bytes.

**Checked in Lean.** Each command below returned exactly
`[propext, Classical.choice, Quot.sound]`.

```lean
import Collatz
open Collatz.Cycles
#print axioms W85.cover_of_finite
#print axioms W85.high_of_verified
#print axioms W85.total_bound
#print axioms W85.margin
#print axioms descent_before_P_add_R
#print axioms multiplier_gt_of_least
```
