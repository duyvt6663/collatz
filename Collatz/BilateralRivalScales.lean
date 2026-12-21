import Collatz.Affine
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Defs

/-!
# Exponentially Small Mass for Bilateral Active Rivals Across Scales (`W2048` / `N4814`)

Standalone, kernel-verified Lean `v4.33.1` formalization of all deterministic, combinatorial,
probabilistic, and dynamical pillars of **`W2048`** (*"Exponentially small mass for many distinct
active rivals on both sides, up to logarithmically many at one date"*, Solver 2 · TK545 · L260 on
`N4814`, inbox `#14098`):

1. **§2 Killed Supermartingale / Factor-`1/2` Class-Count Contraction & Exponential Tail
   (`W2048` Eqs. (3)–(4))**:
   - Algebraic cut-contraction inequality
     `C₂ * (1 + d * z + √(z * (z + log(2 * b)) / b) * A) ≤ A / 2`
     for `A ≥ z` and `z ≤ c₀ * √b` under explicit constructive parameter choices (including an
     unconditional proof that `log(2 * b) ≤ 3 * c₀ * √b` for `b ≥ max 1 (4 / c₀ ^ 6)`).
   - Discrete-time stopped/killed nonnegative process contraction (`E[X_{t+1}] ≤ (1 / 2) * E[X_t]`
     implies `E[X_m] ≤ (1 / 2) ^ m * E[X_0]`), persistence lower bound
     `z * P(z ≤ A_m ∧ noBadCut) ≤ E[X_m]`, and exponential tail
     `P(z ≤ A_m ∧ noBadCut) ≤ (1 / 2) ^ z * E[A_0] / z` when `m ≥ z`.
   - Discrete layer-cake identity and uniform `k`-independent truncated MGF bound
     `E[exp(θ * min(X, k))] ≤ C₄` from `P(X ≥ z) ≤ C * exp(-c * z)` (`0 ≤ θ < c`).

2. **§3 & §7 Five-Color Dyadic Annulus Covering (`blocks v h`) & Multi-Color Exponential Upper
   Bound (`W2048` Eqs. (1)–(2))**:
   - Exact 5-color dyadic block generator `blocks v h` (and left-to-right `sortedBlocks v h`),
     proved symbolically for **all even `h ≥ 2` and all grid multiples `v = h * i`**:
     * exact contiguous partition of `[0, v - h)` (empty when `i ≤ 1`),
     * `color < 5`, `h / 2 ≤ size`, and `start + 2 * size ≤ v` on every block,
     * age rounding: every launch `s` of age `u - s ≥ 2 * h` at `u ∈ [v, v + h)` satisfies
       `s ≤ u - 2 * h < v - h` (and in `ℤ`, `(u : ℤ) - 2 * (h : ℤ) < max 0 ((v : ℤ) - (h : ℤ))`),
     * same-color bit-support disjointness: `a < b ∧ c = d → a + 2 * r ≤ b`, hence
       `Disjoint [a, a + 2 * r) [b, b + 2 * s)`,
     * logarithmic block count `(blocks v h).length ≤ 2 * Nat.log 2 (v / h) + 2` (and real log form).
   - 5-color pigeonhole, truncation equivalence `k ≤ ∑ min(X_i, k) ↔ k ≤ ∑ X_i`, 5-color Chernoff
     bound `5 * exp(-θ * k / 5) * C₄ ^ M`, grid union bound, finite weighted Cauchy–Schwarz, and
     `W2014`-style band-sum transport upper bounds (`W2048` Eqs. (1) & (2) upper).

3. **§§4–6 Geometric Launch Scales, Two-Sweep Displacement Budgets, Side-Separated Coalescing
   Absorption, & Band-Sum Lower Bound (`W2048` Eqs. (5)–(9) & `check_budgets`)**:
   - Geometric stage lengths `scaleLen lam m D i = ⌊lam * m / (16 * D ^ (i - 1))⌋₊` with exact
     floor-monotonicity `D ^ (i - j) * scaleLen lam m D i ≤ scaleLen lam m D j`.
   - Two-sweep total duration `< (2 * D / (D - 1)) * D ^ (k - 1) ≤ 4 * D ^ (k - 1)` for all
     `k ≥ 1` and `D ≥ 2` (in particular `D ≥ 256 = 4 ^ 4`), giving `< lam * m / 4` total steps.
   - Older-scale displacement allowance sum `< 1 / (16 * (r - 1)) ≤ 1 / 48 < 1 / 4` across the full
     outward+inward sweep `[0..k-1] ++ [k-2..0]` for all `k ≥ 1`, `j < k`, and `r ≥ 4` (over both
     `ℝ` and `ℚ`), preserving `[a * √n_j / 2, 2 * b * √n_j]` and disjointness across scales when
     `4 * b < a * √D`.
   - Symbolic proof for all `k ≥ 1` that inward-to-outward side-separated coalescing terminates
     with `groups(0, +1) = {(j, +1) : j < k}` and `groups(0, -1) = {(j, -1) : j < k}`, leaving
     **3** terminal classes `{lower, main, upper}` regardless of `k`.
   - Inductive cut lower bound `(p / 2) ^ k * (p') ^ (k - 1) - C / m ^ 3 ≥ c₁₂ * exp(-C₁₁ * k)`
     and band-sum lower bounds (`W2048` Eqs. (8), (9), (1), (2)).

4. **§7 Conditional Rival-Class Census Shift-Invariance (`check_census`) & `decide +kernel`
   Certificates**:
   - Unit-bit toggle rival trajectory `rivalState x n s` under `Collatz.T₁`, high-start positivity
     (`M ≥ 1`), shift concatenation, affine `2 ^ (2 * b)`-periodicity, `ZMod (2 ^ (2 * b))` affine
     permutation, symbolic shift-invariance of the conditional rival-class census histogram for all
     `(b, shift, r, M)`, and in-kernel `decide +kernel` certificates for `check_blocks`,
     `check_budgets`, and `check_census`.
-/

namespace Collatz
namespace BilateralRivalScales

open Finset Collatz.Cycles Collatz.Affine

/-!
## Section 1: §2 Killed Supermartingale Contraction, Exponential Tail, and Truncated MGF
-/

/-- The conditional expectation upper-bound expression on a single cut from `W2048` Eq. (4):
`C₂ * (1 + d * z + √(z * (z + log(2 * b)) / b) * A)`. -/
noncomputable def cutExpectationBound (C₂ d z b A : ℝ) : ℝ :=
  C₂ * (1 + d * z + Real.sqrt (z * (z + Real.log (2 * b)) / b) * A)

/-- General algebraic `1 / 2`-contraction criterion for `W2048` Eq. (4):
if each of the three normalized coefficients is at most `1 / 6` and `z₀ ≤ z ≤ A`, then
`cutExpectationBound C₂ d z b A ≤ A / 2`. -/
theorem cut_contraction_half_of_bounds
    {C₂ d z₀ z b A : ℝ}
    (_hC₂ : 0 ≤ C₂) (_hd : 0 ≤ d) (hz₀ : 0 < z₀)
    (h1 : C₂ ≤ z₀ / 6)
    (h2 : C₂ * d ≤ 1 / 6)
    (h3 : C₂ * Real.sqrt (z * (z + Real.log (2 * b)) / b) ≤ 1 / 6)
    (hz : z₀ ≤ z) (hA : z ≤ A) :
    cutExpectationBound C₂ d z b A ≤ A / 2 := by
  unfold cutExpectationBound
  have hA_pos : 0 ≤ A := le_trans (le_of_lt hz₀) (le_trans hz hA)
  have hz_pos : 0 ≤ z := le_trans (le_of_lt hz₀) hz
  have hterm1 : C₂ * 1 ≤ A / 6 := by linarith
  have hterm2 : C₂ * (d * z) ≤ A / 6 := by
    calc C₂ * (d * z) = (C₂ * d) * z := by ring
      _ ≤ (1 / 6) * z := mul_le_mul_of_nonneg_right h2 hz_pos
      _ ≤ (1 / 6) * A := by linarith
      _ = A / 6 := by ring
  have hterm3 : C₂ * (Real.sqrt (z * (z + Real.log (2 * b)) / b) * A) ≤ A / 6 := by
    calc C₂ * (Real.sqrt (z * (z + Real.log (2 * b)) / b) * A)
        = (C₂ * Real.sqrt (z * (z + Real.log (2 * b)) / b)) * A := by ring
      _ ≤ (1 / 6) * A := mul_le_mul_of_nonneg_right h3 hA_pos
      _ = A / 6 := by ring
  linarith

/-- Constructive elementary dominance `log(2 * b) ≤ 3 * c₀ * √b` for all `b ≥ max 1 (4 / c₀ ^ 6)`
when `c₀ > 0`, proved via `t ≤ t + 1 ≤ exp t ⟹ t ^ 3 ≤ exp (3 * t)` at `t = c₀ * √b`. -/
theorem log_two_mul_le_three_mul_sqrt
    {c₀ b : ℝ} (hc₀ : 0 < c₀) (hb : max 1 (4 / c₀ ^ 6) ≤ b) :
    Real.log (2 * b) ≤ 3 * c₀ * Real.sqrt b := by
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hb_c : 4 / c₀ ^ 6 ≤ b := le_trans (le_max_right _ _) hb
  have hsq_ge : 2 / c₀ ^ 3 ≤ Real.sqrt b := by
    have hnonneg : 0 ≤ 2 / c₀ ^ 3 := by positivity
    rw [← Real.sqrt_sq hnonneg]
    apply Real.sqrt_le_sqrt
    have hsq : (2 / c₀ ^ 3) ^ 2 = 4 / c₀ ^ 6 := by ring
    linarith
  have hc3_pos : 0 < c₀ ^ 3 := pow_pos hc₀ 3
  have hmul : 2 ≤ c₀ ^ 3 * Real.sqrt b := by
    have h := mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hc3_pos)
    have hcancel : c₀ ^ 3 * (2 / c₀ ^ 3) = 2 := by
      field_simp [ne_of_gt hc3_pos]
    linarith
  have h2b_le_cube : 2 * b ≤ (c₀ * Real.sqrt b) ^ 3 := by
    have hsq_b : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt (le_of_lt hb_pos)
    have hcube : (c₀ * Real.sqrt b) ^ 3 = (c₀ ^ 3 * Real.sqrt b) * b := by
      calc (c₀ * Real.sqrt b) ^ 3
          = c₀ ^ 3 * (Real.sqrt b * (Real.sqrt b * Real.sqrt b)) := by ring
        _ = (c₀ ^ 3 * Real.sqrt b) * b := by rw [hsq_b]; ring
    rw [hcube]
    nlinarith
  have ht_nonneg : 0 ≤ c₀ * Real.sqrt b := by positivity
  have ht_le_exp : c₀ * Real.sqrt b ≤ Real.exp (c₀ * Real.sqrt b) := by
    linarith [Real.add_one_le_exp (c₀ * Real.sqrt b)]
  have hcube_le_exp : (c₀ * Real.sqrt b) ^ 3 ≤ Real.exp (3 * c₀ * Real.sqrt b) := by
    have hpow : (c₀ * Real.sqrt b) ^ 3 ≤ (Real.exp (c₀ * Real.sqrt b)) ^ 3 :=
      pow_le_pow_left₀ ht_nonneg ht_le_exp 3
    have hexp3 : (Real.exp (c₀ * Real.sqrt b)) ^ 3 = Real.exp (3 * c₀ * Real.sqrt b) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    linarith
  have h2b_pos : 0 < 2 * b := by positivity
  calc Real.log (2 * b)
      ≤ Real.log (Real.exp (3 * c₀ * Real.sqrt b)) :=
        Real.log_le_log h2b_pos (le_trans h2b_le_cube hcube_le_exp)
    _ = 3 * c₀ * Real.sqrt b := Real.log_exp _

/-- Explicit parameter theorem for `W2048` Eq. (4): whenever `0 < C₂`, `0 ≤ d ≤ 1 / (6 * C₂)`,
`0 < c₀ ≤ 1 / (12 * C₂)`, `max 1 (6 * C₂) ≤ z₀`, `max 1 (4 / c₀ ^ 6) ≤ b`, `z₀ ≤ z ≤ c₀ * √b`,
and `z ≤ A`, the conditional expectation bound is at most `A / 2`. -/
theorem cut_contraction_half_explicit
    {C₂ d c₀ z₀ z b A : ℝ}
    (hC₂ : 0 < C₂)
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / (6 * C₂))
    (hc₀0 : 0 < c₀) (hc₀ : c₀ ≤ 1 / (12 * C₂))
    (hz₀ : max 1 (6 * C₂) ≤ z₀)
    (hb : max 1 (4 / c₀ ^ 6) ≤ b)
    (hz_lo : z₀ ≤ z) (hz_hi : z ≤ c₀ * Real.sqrt b)
    (hA : z ≤ A) :
    cutExpectationBound C₂ d z b A ≤ A / 2 := by
  have hz₀_pos : 0 < z₀ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hz₀)
  have hz₀_C₂ : 6 * C₂ ≤ z₀ := le_trans (le_max_right _ _) hz₀
  have h1 : C₂ ≤ z₀ / 6 := by linarith
  have h2 : C₂ * d ≤ 1 / 6 := by
    have h := mul_le_mul_of_nonneg_left hd (le_of_lt hC₂)
    have hcancel : C₂ * (1 / (6 * C₂)) = 1 / 6 := by
      field_simp [ne_of_gt hC₂]
    linarith
  have hlog : Real.log (2 * b) ≤ 3 * c₀ * Real.sqrt b :=
    log_two_mul_le_three_mul_sqrt hc₀0 hb
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hb)
  have hz_nonneg : 0 ≤ z := le_trans (le_of_lt hz₀_pos) hz_lo
  have hrad_le : z * (z + Real.log (2 * b)) / b ≤ (2 * c₀) ^ 2 := by
    have hsum : z + Real.log (2 * b) ≤ 4 * c₀ * Real.sqrt b := by linarith
    have h4_nonneg : 0 ≤ 4 * c₀ * Real.sqrt b := by positivity
    have hprod : z * (z + Real.log (2 * b)) ≤ (2 * c₀) ^ 2 * b := by
      calc z * (z + Real.log (2 * b))
          ≤ z * (4 * c₀ * Real.sqrt b) := mul_le_mul_of_nonneg_left hsum hz_nonneg
        _ ≤ (c₀ * Real.sqrt b) * (4 * c₀ * Real.sqrt b) :=
            mul_le_mul_of_nonneg_right hz_hi h4_nonneg
        _ = 4 * c₀ ^ 2 * (Real.sqrt b * Real.sqrt b) := by ring
        _ = (2 * c₀) ^ 2 * b := by rw [Real.mul_self_sqrt (le_of_lt hb_pos)]; ring
    exact (div_le_iff₀ hb_pos).mpr hprod
  have hsqrt_le : Real.sqrt (z * (z + Real.log (2 * b)) / b) ≤ 2 * c₀ := by
    calc Real.sqrt (z * (z + Real.log (2 * b)) / b)
        ≤ Real.sqrt ((2 * c₀) ^ 2) := Real.sqrt_le_sqrt hrad_le
      _ = 2 * c₀ := Real.sqrt_sq (by positivity)
  have h3 : C₂ * Real.sqrt (z * (z + Real.log (2 * b)) / b) ≤ 1 / 6 := by
    calc C₂ * Real.sqrt (z * (z + Real.log (2 * b)) / b)
        ≤ C₂ * (2 * c₀) := mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hC₂)
      _ = (2 * C₂) * c₀ := by ring
      _ ≤ (2 * C₂) * (1 / (12 * C₂)) :=
          mul_le_mul_of_nonneg_left hc₀ (by positivity)
      _ = 1 / 6 := by field_simp [ne_of_gt hC₂]; ring
  exact cut_contraction_half_of_bounds (le_of_lt hC₂) hd0 hz₀_pos h1 h2 h3 hz_lo hA

/-- Existence of valid contraction constants `(d, c₀, z₀, b₀)` for every `C₂ > 0` (`W2048` §2
line 61). -/
theorem exists_cut_contraction_params (C₂ : ℝ) (hC₂ : 0 < C₂) :
    ∃ d > 0, ∃ c₀ > 0, ∃ z₀ ≥ 1, ∃ b₀ ≥ 1,
      ∀ ⦃b z A : ℝ⦄, b₀ ≤ b → z₀ ≤ z → z ≤ c₀ * Real.sqrt b → z ≤ A →
        cutExpectationBound C₂ d z b A ≤ A / 2 := by
  refine ⟨1 / (6 * C₂), by positivity, 1 / (12 * C₂), by positivity,
    max 1 (6 * C₂), le_max_left _ _, max 1 (4 / (1 / (12 * C₂)) ^ 6), le_max_left _ _, ?_⟩
  intro b z A hb hz_lo hz_hi hA
  exact cut_contraction_half_explicit hC₂ (by positivity) (le_refl _) (by positivity) (le_refl _)
    (le_refl _) hb hz_lo hz_hi hA

/-- Abstract `m`-step factor-`1 / 2` expectation contraction:
`E (t + 1) ≤ (1 / 2) * E t` for `t < m` implies `E m ≤ (1 / 2) ^ m * E 0`. -/
theorem expect_contraction_half_pow
    (E : ℕ → ℝ) (m : ℕ)
    (hstep : ∀ t < m, E (t + 1) ≤ (1 / 2 : ℝ) * E t) :
    E m ≤ (1 / 2 : ℝ) ^ m * E 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : E (m + 1) ≤ (1 / 2 : ℝ) * E m := hstep m (Nat.lt_succ_self m)
    have hprev : E m ≤ (1 / 2 : ℝ) ^ m * E 0 :=
      ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    calc E (m + 1)
        ≤ (1 / 2 : ℝ) * E m := hm
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * E 0) := by linarith
      _ = (1 / 2 : ℝ) ^ (m + 1) * E 0 := by rw [pow_succ']; ring

/-- Discrete-time killed class-count process (`W2048` §2 line 63):
kills the count to `0` as soon as a cut fails its span/offset test (`goodCut j ω`) or the count
falls below `z`. -/
noncomputable def killedCount {Ω : Type*}
    (A : ℕ → Ω → ℝ) (goodCut : ℕ → Ω → Prop) [∀ j, DecidablePred (goodCut j)]
    (z : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  if ∀ j < t, goodCut j ω ∧ z ≤ A j ω then A t ω else 0

@[simp]
theorem killedCount_zero {Ω : Type*}
    (A : ℕ → Ω → ℝ) (goodCut : ℕ → Ω → Prop) [∀ j, DecidablePred (goodCut j)]
    (z : ℝ) (ω : Ω) :
    killedCount A goodCut z 0 ω = A 0 ω := by
  simp [killedCount]

theorem killedCount_nonneg {Ω : Type*}
    (S : Finset Ω) (A : ℕ → Ω → ℝ)
    (goodCut : ℕ → Ω → Prop) [∀ j, DecidablePred (goodCut j)]
    (hA : ∀ t, ∀ ω ∈ S, 0 ≤ A t ω)
    (z : ℝ) (t : ℕ) {ω : Ω} (hω : ω ∈ S) :
    0 ≤ killedCount A goodCut z t ω := by
  unfold killedCount
  split_ifs
  · exact hA t ω hω
  · exact le_refl 0

/-- Single-step expectation contraction of `killedCount`: if on the active good prefix at cut `t`
(`∀ j ≤ t, goodCut j ω ∧ z ≤ A j ω`) the expected next count is at most `(1 / 2)` of the current
count, then `E[killedCount (t + 1)] ≤ (1 / 2) * E[killedCount t]`. -/
theorem expect_killedCount_step {Ω : Type*}
    (S : Finset Ω) (μ : Ω → ℝ) (hμ : ∀ ω ∈ S, 0 ≤ μ ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ t, ∀ ω ∈ S, 0 ≤ A t ω)
    (goodCut : ℕ → Ω → Prop) [∀ j, DecidablePred (goodCut j)]
    (z : ℝ) (t : ℕ)
    (hcut :
      ∑ ω ∈ S.filter (fun ω => ∀ j ≤ t, goodCut j ω ∧ z ≤ A j ω), μ ω * A (t + 1) ω ≤
        (1 / 2 : ℝ) *
          ∑ ω ∈ S.filter (fun ω => ∀ j ≤ t, goodCut j ω ∧ z ≤ A j ω), μ ω * A t ω) :
    ∑ ω ∈ S, μ ω * killedCount A goodCut z (t + 1) ω ≤
      (1 / 2 : ℝ) * ∑ ω ∈ S, μ ω * killedCount A goodCut z t ω := by
  have hEqL :
      ∑ ω ∈ S, μ ω * killedCount A goodCut z (t + 1) ω =
        ∑ ω ∈ S.filter (fun ω => ∀ j ≤ t, goodCut j ω ∧ z ≤ A j ω), μ ω * A (t + 1) ω := by
    rw [sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    unfold killedCount
    have hiff : (∀ j < t + 1, goodCut j ω ∧ z ≤ A j ω) ↔ (∀ j ≤ t, goodCut j ω ∧ z ≤ A j ω) := by
      constructor <;> intro h j hj
      · exact h j (Nat.lt_succ_of_le hj)
      · exact h j (Nat.le_of_lt_succ hj)
    by_cases h : ∀ j ≤ t, goodCut j ω ∧ z ≤ A j ω
    · have h' : ∀ j < t + 1, goodCut j ω ∧ z ≤ A j ω := hiff.mpr h
      rw [if_pos h', if_pos h]
    · have h' : ¬ ∀ j < t + 1, goodCut j ω ∧ z ≤ A j ω := fun hc => h (hiff.mp hc)
      rw [if_neg h', if_neg h]
      ring
  have hLeR :
      ∑ ω ∈ S.filter (fun ω => ∀ j ≤ t, goodCut j ω ∧ z ≤ A j ω), μ ω * A t ω ≤
        ∑ ω ∈ S, μ ω * killedCount A goodCut z t ω := by
    rw [sum_filter]
    refine sum_le_sum fun ω hω => ?_
    unfold killedCount
    by_cases h : ∀ j ≤ t, goodCut j ω ∧ z ≤ A j ω
    · have hlt : ∀ j < t, goodCut j ω ∧ z ≤ A j ω :=
        fun j hj => h j (le_of_lt hj)
      rw [if_pos h, if_pos hlt]
    · rw [if_neg h]
      split_ifs
      · exact mul_nonneg (hμ ω hω) (hA t ω hω)
      · simp
  calc ∑ ω ∈ S, μ ω * killedCount A goodCut z (t + 1) ω
      = ∑ ω ∈ S.filter (fun ω => ∀ j ≤ t, goodCut j ω ∧ z ≤ A j ω), μ ω * A (t + 1) ω := hEqL
    _ ≤ (1 / 2 : ℝ) *
          ∑ ω ∈ S.filter (fun ω => ∀ j ≤ t, goodCut j ω ∧ z ≤ A j ω), μ ω * A t ω := hcut
    _ ≤ (1 / 2 : ℝ) * ∑ ω ∈ S, μ ω * killedCount A goodCut z t ω := by linarith

/-- Across `m` cuts satisfying Eq. (4) contraction, `E[killedCount m] ≤ (1 / 2) ^ m * E[A 0]`. -/
theorem expect_killedCount_le_half_pow {Ω : Type*}
    (S : Finset Ω) (μ : Ω → ℝ) (hμ : ∀ ω ∈ S, 0 ≤ μ ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ t, ∀ ω ∈ S, 0 ≤ A t ω)
    (goodCut : ℕ → Ω → Prop) [∀ j, DecidablePred (goodCut j)]
    (z : ℝ) (m : ℕ)
    (hcuts : ∀ t < m,
      ∑ ω ∈ S.filter (fun ω => ∀ j ≤ t, goodCut j ω ∧ z ≤ A j ω), μ ω * A (t + 1) ω ≤
        (1 / 2 : ℝ) *
          ∑ ω ∈ S.filter (fun ω => ∀ j ≤ t, goodCut j ω ∧ z ≤ A j ω), μ ω * A t ω) :
    ∑ ω ∈ S, μ ω * killedCount A goodCut z m ω ≤
      (1 / 2 : ℝ) ^ m * ∑ ω ∈ S, μ ω * A 0 ω := by
  have h := expect_contraction_half_pow
    (fun t => ∑ ω ∈ S, μ ω * killedCount A goodCut z t ω) m
    (fun t ht => expect_killedCount_step S μ hμ A hA goodCut z t (hcuts t ht))
  simpa using h

/-- Persistence Markov lower bound (`W2048` §2 line 63): since equality of affine forms persists,
`A` is nonincreasing (`A (t + 1) ω ≤ A t ω`); hence `z ≤ A m ω ∧ (∀ j < m, goodCut j ω)` implies
`z ≤ killedCount m ω`, giving `z * P(z ≤ A m ∧ noBadCut) ≤ E[killedCount m]`. -/
theorem persistence_prob_mul_le_expect_killedCount {Ω : Type*}
    (S : Finset Ω) (μ : Ω → ℝ) (hμ : ∀ ω ∈ S, 0 ≤ μ ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ t, ∀ ω ∈ S, 0 ≤ A t ω)
    {z : ℝ} {m : ℕ}
    (hpersist : ∀ t < m, ∀ ω ∈ S, A (t + 1) ω ≤ A t ω)
    (goodCut : ℕ → Ω → Prop) [∀ j, DecidablePred (goodCut j)]
    [DecidablePred (fun ω => z ≤ A m ω ∧ ∀ j < m, goodCut j ω)] :
    z * (∑ ω ∈ S.filter (fun ω => z ≤ A m ω ∧ ∀ j < m, goodCut j ω), μ ω) ≤
      ∑ ω ∈ S, μ ω * killedCount A goodCut z m ω := by
  have hmono : ∀ ω ∈ S, ∀ j ≤ m, A m ω ≤ A j ω := by
    intro ω hω
    have hstep_back : ∀ d, d ≤ m → A m ω ≤ A (m - d) ω := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hd_lt : m - (d + 1) < m := Nat.sub_lt (lt_of_lt_of_le (Nat.succ_pos d) hd) (Nat.succ_pos d)
        have hsucc : m - (d + 1) + 1 = m - d := by omega
        calc A m ω ≤ A (m - d) ω := ih (le_of_lt hd)
          _ = A (m - (d + 1) + 1) ω := by rw [hsucc]
          _ ≤ A (m - (d + 1)) ω := hpersist (m - (d + 1)) hd_lt ω hω
    intro j hj
    have hd : m - j ≤ m := Nat.sub_le m j
    have hsub : m - (m - j) = j := by omega
    simpa [hsub] using hstep_back (m - j) hd
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun ω hω => ?_
  by_cases hgood : z ≤ A m ω ∧ ∀ j < m, goodCut j ω
  · rw [if_pos hgood]
    have halive : ∀ j < m, goodCut j ω ∧ z ≤ A j ω := by
      intro j hj
      exact ⟨hgood.2 j hj, le_trans hgood.1 (hmono ω hω j (le_of_lt hj))⟩
    unfold killedCount
    rw [if_pos halive]
    calc z * μ ω = μ ω * z := mul_comm z (μ ω)
      _ ≤ μ ω * A m ω := mul_le_mul_of_nonneg_left hgood.1 (hμ ω hω)
  · rw [if_neg hgood]
    exact mul_nonneg (hμ ω hω) (killedCount_nonneg S A goodCut hA z m hω)

/-- Exponential tail bound on good prefixes (`W2048` §2 line 63):
when the number of cuts `m` satisfies `z_nat ≤ m` (`1 ≤ z_nat`),
`P(z_nat ≤ A m ∧ noBadCut) ≤ (1 / 2) ^ z_nat * E[A 0] / z_nat`. -/
theorem prob_survive_noBadCut_le_two_inv_pow {Ω : Type*}
    (S : Finset Ω) (μ : Ω → ℝ) (hμ : ∀ ω ∈ S, 0 ≤ μ ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ t, ∀ ω ∈ S, 0 ≤ A t ω)
    {z_nat m : ℕ} (hz : 1 ≤ z_nat) (hm : z_nat ≤ m)
    (hpersist : ∀ t < m, ∀ ω ∈ S, A (t + 1) ω ≤ A t ω)
    (goodCut : ℕ → Ω → Prop) [∀ j, DecidablePred (goodCut j)]
    [DecidablePred (fun ω => (z_nat : ℝ) ≤ A m ω ∧ ∀ j < m, goodCut j ω)]
    (hcuts : ∀ t < m,
      ∑ ω ∈ S.filter (fun ω => ∀ j ≤ t, goodCut j ω ∧ (z_nat : ℝ) ≤ A j ω), μ ω * A (t + 1) ω ≤
        (1 / 2 : ℝ) *
          ∑ ω ∈ S.filter (fun ω => ∀ j ≤ t, goodCut j ω ∧ (z_nat : ℝ) ≤ A j ω), μ ω * A t ω) :
    (∑ ω ∈ S.filter (fun ω => (z_nat : ℝ) ≤ A m ω ∧ ∀ j < m, goodCut j ω), μ ω) ≤
      (1 / 2 : ℝ) ^ z_nat * (∑ ω ∈ S, μ ω * A 0 ω) / (z_nat : ℝ) := by
  have hz_pos : (0 : ℝ) < (z_nat : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hz)
  have h1 := persistence_prob_mul_le_expect_killedCount S μ hμ A hA hpersist goodCut
    (z := (z_nat : ℝ)) (m := m)
  have h2 := expect_killedCount_le_half_pow S μ hμ A hA goodCut (z_nat : ℝ) m hcuts
  have hE0_nonneg : 0 ≤ ∑ ω ∈ S, μ ω * A 0 ω :=
    sum_nonneg fun ω hω => mul_nonneg (hμ ω hω) (hA 0 ω hω)
  have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ z_nat :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have h3 :
      (z_nat : ℝ) *
        (∑ ω ∈ S.filter (fun ω => (z_nat : ℝ) ≤ A m ω ∧ ∀ j < m, goodCut j ω), μ ω) ≤
        (1 / 2 : ℝ) ^ z_nat * (∑ ω ∈ S, μ ω * A 0 ω) := by
    calc (z_nat : ℝ) *
          (∑ ω ∈ S.filter (fun ω => (z_nat : ℝ) ≤ A m ω ∧ ∀ j < m, goodCut j ω), μ ω)
        ≤ (1 / 2 : ℝ) ^ m * (∑ ω ∈ S, μ ω * A 0 ω) := le_trans h1 h2
      _ ≤ (1 / 2 : ℝ) ^ z_nat * (∑ ω ∈ S, μ ω * A 0 ω) :=
          mul_le_mul_of_nonneg_right hpow hE0_nonneg
  rw [le_div_iff₀ hz_pos]
  linarith

/-- Full `W2048` Eq. (3) decomposition adding the exceptional bad-cut event:
`P(z_nat ≤ A m) ≤ (1 / 2) ^ z_nat * E[A 0] / z_nat + P(∃ j < m, ¬ goodCut j)`. -/
theorem prob_classCount_ge_le_add_badCut {Ω : Type*}
    (S : Finset Ω) (μ : Ω → ℝ) (hμ : ∀ ω ∈ S, 0 ≤ μ ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ t, ∀ ω ∈ S, 0 ≤ A t ω)
    {z_nat m : ℕ} (hz : 1 ≤ z_nat) (hm : z_nat ≤ m)
    (hpersist : ∀ t < m, ∀ ω ∈ S, A (t + 1) ω ≤ A t ω)
    (goodCut : ℕ → Ω → Prop) [∀ j, DecidablePred (goodCut j)]
    [DecidablePred (fun ω => (z_nat : ℝ) ≤ A m ω)]
    [DecidablePred (fun ω => (z_nat : ℝ) ≤ A m ω ∧ ∀ j < m, goodCut j ω)]
    [DecidablePred (fun ω => ¬ ∀ j < m, goodCut j ω)]
    (hcuts : ∀ t < m,
      ∑ ω ∈ S.filter (fun ω => ∀ j ≤ t, goodCut j ω ∧ (z_nat : ℝ) ≤ A j ω), μ ω * A (t + 1) ω ≤
        (1 / 2 : ℝ) *
          ∑ ω ∈ S.filter (fun ω => ∀ j ≤ t, goodCut j ω ∧ (z_nat : ℝ) ≤ A j ω), μ ω * A t ω) :
    (∑ ω ∈ S.filter (fun ω => (z_nat : ℝ) ≤ A m ω), μ ω) ≤
      (1 / 2 : ℝ) ^ z_nat * (∑ ω ∈ S, μ ω * A 0 ω) / (z_nat : ℝ) +
        (∑ ω ∈ S.filter (fun ω => ¬ ∀ j < m, goodCut j ω), μ ω) := by
  have hsplit :
      (∑ ω ∈ S.filter (fun ω => (z_nat : ℝ) ≤ A m ω), μ ω) ≤
        (∑ ω ∈ S.filter (fun ω => (z_nat : ℝ) ≤ A m ω ∧ ∀ j < m, goodCut j ω), μ ω) +
          (∑ ω ∈ S.filter (fun ω => ¬ ∀ j < m, goodCut j ω), μ ω) := by
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun ω hω => ?_
    by_cases h1 : (z_nat : ℝ) ≤ A m ω
    · by_cases h2 : ∀ j < m, goodCut j ω
      · rw [if_pos h1, if_pos ⟨h1, h2⟩, if_neg (not_not.mpr h2)]
        linarith
      · rw [if_pos h1, if_neg (fun hc => h2 hc.2), if_pos h2]
        linarith
    · by_cases h2 : ∀ j < m, goodCut j ω
      · rw [if_neg h1, if_neg (fun hc => h1 hc.1), if_neg (not_not.mpr h2)]
        linarith
      · rw [if_neg h1, if_neg (fun hc => h1 hc.1), if_pos h2]
        linarith [hμ ω hω]
  have hgood := prob_survive_noBadCut_le_two_inv_pow S μ hμ A hA hz hm hpersist goodCut hcuts
  linarith

/-- Discrete telescoping layer-cake identity for `exp(θ * min n k)`:
`exp(θ * min n k) = 1 + ∑_{z=1}^k (exp(θ * z) - exp(θ * (z - 1))) * 1_{z ≤ n}`. -/
theorem exp_mul_min_layer_cake (θ : ℝ) (n k : ℕ) :
    Real.exp (θ * ((min n k : ℕ) : ℝ)) =
      1 + ∑ z ∈ Finset.Icc 1 k,
        (Real.exp (θ * (z : ℝ)) - Real.exp (θ * ((z - 1 : ℕ) : ℝ))) *
          (if z ≤ n then (1 : ℝ) else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1le : 1 ≤ k + 1 := by omega
    rw [Finset.sum_Icc_succ_top h1le, ← add_assoc, ← ih]
    by_cases hkn : k + 1 ≤ n
    · have hmin1 : min n (k + 1) = k + 1 := Nat.min_eq_right hkn
      have hmin0 : min n k = k := Nat.min_eq_right (le_of_lt hkn)
      rw [hmin0, hmin1, if_pos hkn]
      simp only [mul_one, Nat.add_sub_cancel]
      ring
    · have hn_le : n ≤ k := by omega
      have hmin1 : min n (k + 1) = n := Nat.min_eq_left (Nat.le_succ_of_le hn_le)
      have hmin0 : min n k = n := Nat.min_eq_left hn_le
      rw [hmin0, hmin1, if_neg hkn]
      ring

/-- Partial geometric sum bound `∑_{z=1}^k q^z ≤ q / (1 - q)` for `0 ≤ q < 1` and all `k : ℕ`. -/
theorem sum_Icc_pow_le_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    ∑ z ∈ Finset.Icc 1 k, q ^ z ≤ q / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [le_div_iff₀ h1q]
  have hident : (∑ z ∈ Finset.Icc 1 k, q ^ z) * (1 - q) = q * (1 - q ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1le : 1 ≤ k + 1 := by omega
      rw [Finset.sum_Icc_succ_top h1le, add_mul, ih, pow_succ]
      ring
  rw [hident]
  have hqk_nonneg : 0 ≤ q ^ (k + 1) := pow_nonneg hq0 (k + 1)
  have hprod : q * (1 - q ^ k) = q - q ^ (k + 1) := by rw [pow_succ]; ring
  linarith

/-- Uniform `k`-independent truncated MGF bound (`W2048` §2 Eq. (3) → §3 line 91):
if `P(X ≥ z) ≤ C * exp(-c * z)` holds on the truncated range `1 ≤ z ≤ k` with `0 ≤ θ < c`,
`0 ≤ C`, and total mass `∑ ω ∈ S, μ ω ≤ 1`, then
`E[exp(θ * min(X, k))] ≤ 1 + C * exp(-(c - θ)) / (1 - exp(-(c - θ)))` uniformly in `k`! -/
theorem truncated_mgf_le_of_exp_tail {Ω : Type*}
    (S : Finset Ω) (μ : Ω → ℝ) (_hμ : ∀ ω ∈ S, 0 ≤ μ ω) (hmass : ∑ ω ∈ S, μ ω ≤ 1)
    (X : Ω → ℕ) {θ c C : ℝ} {k : ℕ}
    (hθ0 : 0 ≤ θ) (hθc : θ < c) (hC : 0 ≤ C)
    (htail : ∀ z : ℕ, 1 ≤ z → z ≤ k →
      (∑ ω ∈ S.filter (fun ω => z ≤ X ω), μ ω) ≤ C * Real.exp (-c * (z : ℝ))) :
    ∑ ω ∈ S, μ ω * Real.exp (θ * ((min (X ω) k : ℕ) : ℝ)) ≤
      1 + C * Real.exp (-(c - θ)) / (1 - Real.exp (-(c - θ))) := by
  have hexpand :
      ∑ ω ∈ S, μ ω * Real.exp (θ * ((min (X ω) k : ℕ) : ℝ)) =
        (∑ ω ∈ S, μ ω) +
          ∑ z ∈ Finset.Icc 1 k,
            (Real.exp (θ * (z : ℝ)) - Real.exp (θ * ((z - 1 : ℕ) : ℝ))) *
              (∑ ω ∈ S.filter (fun ω => z ≤ X ω), μ ω) := by
    trans (∑ ω ∈ S, μ ω) +
      ∑ ω ∈ S, ∑ z ∈ Finset.Icc 1 k,
        μ ω * ((Real.exp (θ * (z : ℝ)) - Real.exp (θ * ((z - 1 : ℕ) : ℝ))) *
          (if z ≤ X ω then (1 : ℝ) else 0))
    · rw [← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      rw [exp_mul_min_layer_cake, mul_add, mul_one, mul_sum]
    · congr 1
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_filter]
      calc ∑ ω ∈ S, μ ω * ((Real.exp (θ * (z : ℝ)) - Real.exp (θ * ((z - 1 : ℕ) : ℝ))) *
              (if z ≤ X ω then (1 : ℝ) else 0))
          = ∑ ω ∈ S, (Real.exp (θ * (z : ℝ)) - Real.exp (θ * ((z - 1 : ℕ) : ℝ))) *
              (if z ≤ X ω then μ ω else 0) := by
              refine sum_congr rfl fun ω _ => ?_
              split_ifs <;> ring
        _ = (Real.exp (θ * (z : ℝ)) - Real.exp (θ * ((z - 1 : ℕ) : ℝ))) *
              ∑ ω ∈ S, (if z ≤ X ω then μ ω else 0) := (mul_sum _ _ _).symm
  rw [hexpand]
  have hq0 : 0 ≤ Real.exp (-(c - θ)) := le_of_lt (Real.exp_pos _)
  have hq1 : Real.exp (-(c - θ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hsum_le :
      ∑ z ∈ Finset.Icc 1 k,
        (Real.exp (θ * (z : ℝ)) - Real.exp (θ * ((z - 1 : ℕ) : ℝ))) *
          (∑ ω ∈ S.filter (fun ω => z ≤ X ω), μ ω) ≤
        C * ∑ z ∈ Finset.Icc 1 k, (Real.exp (-(c - θ))) ^ z := by
    rw [mul_sum]
    refine sum_le_sum fun z hz => ?_
    rcases Finset.mem_Icc.mp hz with ⟨hz1, hzk⟩
    have hdiff_nonneg : 0 ≤ Real.exp (θ * (z : ℝ)) - Real.exp (θ * ((z - 1 : ℕ) : ℝ)) := by
      have hzle : ((z - 1 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast Nat.sub_le z 1
      have hmul_le : θ * ((z - 1 : ℕ) : ℝ) ≤ θ * (z : ℝ) :=
        mul_le_mul_of_nonneg_left hzle hθ0
      linarith [Real.exp_le_exp.mpr hmul_le]
    have hdiff_le : Real.exp (θ * (z : ℝ)) - Real.exp (θ * ((z - 1 : ℕ) : ℝ)) ≤
        Real.exp (θ * (z : ℝ)) := by
      linarith [Real.exp_pos (θ * ((z - 1 : ℕ) : ℝ))]
    calc (Real.exp (θ * (z : ℝ)) - Real.exp (θ * ((z - 1 : ℕ) : ℝ))) *
            (∑ ω ∈ S.filter (fun ω => z ≤ X ω), μ ω)
        ≤ (Real.exp (θ * (z : ℝ)) - Real.exp (θ * ((z - 1 : ℕ) : ℝ))) *
            (C * Real.exp (-c * (z : ℝ))) :=
            mul_le_mul_of_nonneg_left (htail z hz1 hzk) hdiff_nonneg
      _ ≤ Real.exp (θ * (z : ℝ)) * (C * Real.exp (-c * (z : ℝ))) :=
            mul_le_mul_of_nonneg_right hdiff_le (by positivity)
      _ = C * (Real.exp (θ * (z : ℝ)) * Real.exp (-c * (z : ℝ))) := by ring
      _ = C * Real.exp ((z : ℝ) * (-(c - θ))) := by
            rw [← Real.exp_add]; congr 2; ring
      _ = C * (Real.exp (-(c - θ))) ^ z := by
            rw [← Real.exp_nat_mul]
  have hgeom := mul_le_mul_of_nonneg_left (sum_Icc_pow_le_div hq0 hq1 k) hC
  have hgeom' : C * (Real.exp (-(c - θ)) / (1 - Real.exp (-(c - θ)))) =
      C * Real.exp (-(c - θ)) / (1 - Real.exp (-(c - θ))) := (mul_div_assoc _ _ _).symm
  linarith

/-!
## Section 2: §3 & §7 Five-Color Dyadic Annulus Covering (`blocks v h`) & Multi-Color Upper Bound
-/

/-- Recursive auxiliary matching Python's exact `blocks(v, h)` yield order (`W2048` lines 188–198). -/
def blocksAux : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _, _, _ => []
  | fuel + 1, v, r, label =>
      if v ≤ r then []
      else if v < 2 * r then [(0, v - r, 4)]
      else
        (v - 2 * r, r / 2, 2 * label) ::
        (v - 2 * r + r / 2, r / 2, 2 * label + 1) ::
        blocksAux fuel v (2 * r) (1 - label)

/-- The exact 5-color dyadic block generator `blocks v h` (`W2048` §3 & §7 lines 188–198). -/
def blocks (v h : ℕ) : List (ℕ × ℕ × ℕ) :=
  blocksAux v v h 0

/-- Recursive auxiliary producing the same blocks in left-to-right sorted order (`sorted(blocks(v, h))`). -/
def sortedBlocksAux : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _, _, _ => []
  | fuel + 1, v, r, label =>
      if v ≤ r then []
      else if v < 2 * r then [(0, v - r, 4)]
      else
        sortedBlocksAux fuel v (2 * r) (1 - label) ++
        [(v - 2 * r, r / 2, 2 * label), (v - 2 * r + r / 2, r / 2, 2 * label + 1)]

/-- Left-to-right sorted 5-color dyadic block list (`sorted(blocks(v, h))` in `check_blocks`). -/
def sortedBlocks (v h : ℕ) : List (ℕ × ℕ × ℕ) :=
  sortedBlocksAux v v h 0

/-- `blocksAux` is a permutation of `sortedBlocksAux`. -/
theorem blocksAux_perm_sortedBlocksAux (fuel v r label : ℕ) :
    (blocksAux fuel v r label).Perm (sortedBlocksAux fuel v r label) := by
  induction fuel generalizing r label with
  | zero => simp [blocksAux, sortedBlocksAux]
  | succ fuel ih =>
    unfold blocksAux sortedBlocksAux
    split_ifs
    · exact List.Perm.refl _
    · exact List.Perm.refl _
    · change ([(v - 2 * r, r / 2, 2 * label), (v - 2 * r + r / 2, r / 2, 2 * label + 1)] ++
        blocksAux fuel v (2 * r) (1 - label)).Perm _
      exact (List.Perm.append_left _ (ih (2 * r) (1 - label))).trans List.perm_append_comm

/-- `blocks v h` is a permutation of `sortedBlocks v h`. -/
theorem blocks_perm_sortedBlocks (v h : ℕ) :
    (blocks v h).Perm (sortedBlocks v h) :=
  blocksAux_perm_sortedBlocksAux v v h 0

/-- Fuel sufficiency helper: `n < 2 ^ n` for all `n : ℕ`. -/
private theorem lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

/-- When `i ≤ 1` (`v = h * i ≤ h`), `blocks (h * i) h = []` and `sortedBlocks (h * i) h = []`. -/
theorem blocks_eq_nil_of_le_one {h i : ℕ} (hi : i ≤ 1) :
    blocks (h * i) h = [] ∧ sortedBlocks (h * i) h = [] := by
  have hle : h * i ≤ h := by
    calc h * i ≤ h * 1 := Nat.mul_le_mul_left h hi
      _ = h := Nat.mul_one h
  unfold blocks sortedBlocks
  rcases hEq : h * i with _ | n
  · simp [blocksAux, sortedBlocksAux]
  · have hle' : n + 1 ≤ h := by omega
    simp [blocksAux, sortedBlocksAux, hle']

/-- Exact left-to-right contiguous partition predicate from `cur` to `stop`:
every block `(start, size, color)` satisfies `start = cur`, `0 < size`, and advances `cur` to
`start + size`, ending at `stop`. -/
def IsContiguousFrom : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Prop
  | cur, [], stop => cur = stop
  | cur, (start, size, _) :: rest, stop =>
      start = cur ∧ 0 < size ∧ IsContiguousFrom (start + size) rest stop

theorem isContiguousFrom_append (a b c : ℕ) (L₁ L₂ : List (ℕ × ℕ × ℕ))
    (h1 : IsContiguousFrom a L₁ b) (h2 : IsContiguousFrom b L₂ c) :
    IsContiguousFrom a (L₁ ++ L₂) c := by
  induction L₁ generalizing a with
  | nil =>
    simp only [IsContiguousFrom] at h1
    simpa [h1] using h2
  | cons hd tl ih =>
    rcases hd with ⟨st, sz, col⟩
    rcases h1 with ⟨rfl, hsz, hrest⟩
    exact ⟨rfl, hsz, ih (st + sz) hrest⟩

theorem isContiguousFrom_le {a b : ℕ} {L : List (ℕ × ℕ × ℕ)}
    (h : IsContiguousFrom a L b) : a ≤ b := by
  induction L generalizing a with
  | nil =>
    simp only [IsContiguousFrom] at h
    omega
  | cons hd tl ih =>
    rcases hd with ⟨st, sz, col⟩
    rcases h with ⟨rfl, _, hrest⟩
    exact le_trans (Nat.le_add_right st sz) (ih hrest)

theorem mem_of_isContiguousFrom {a b : ℕ} {L : List (ℕ × ℕ × ℕ)}
    (h : IsContiguousFrom a L b) {st sz col : ℕ} (hmem : (st, sz, col) ∈ L) :
    a ≤ st ∧ 0 < sz ∧ st + sz ≤ b := by
  induction L generalizing a with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨st₀, sz₀, col₀⟩
    rcases h with ⟨rfl, hsz₀, hrest⟩
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      exact ⟨le_refl _, hsz₀, isContiguousFrom_le hrest⟩
    · rcases ih hrest htail with ⟨h1, h2, h3⟩
      exact ⟨le_trans (Nat.le_add_right st₀ sz₀) h1, h2, h3⟩

private theorem sortedBlocksAux_contiguous
    (fuel v r label : ℕ) (hr2 : 2 ≤ r) (heven : Even r) (hfuel : v < r * 2 ^ fuel) :
    IsContiguousFrom 0 (sortedBlocksAux fuel v r label) (v - r) := by
  induction fuel generalizing r label with
  | zero =>
    have hvr : v < r := by simpa using hfuel
    simp [sortedBlocksAux, IsContiguousFrom, Nat.sub_eq_zero_of_le (le_of_lt hvr)]
  | succ fuel ih =>
    unfold sortedBlocksAux
    by_cases h1 : v ≤ r
    · simp [h1, IsContiguousFrom, Nat.sub_eq_zero_of_le h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : v < 2 * r
      · simp only [h2, ↓reduceIte]
        unfold IsContiguousFrom
        refine ⟨rfl, by omega, ?_⟩
        unfold IsContiguousFrom
        omega
      · simp only [h2, ↓reduceIte]
        have hr_even2 : 2 * (r / 2) = r := by
          rcases heven with ⟨k, rfl⟩
          omega
        have hfuel' : v < (2 * r) * 2 ^ fuel := by
          calc v < r * 2 ^ (fuel + 1) := hfuel
            _ = (2 * r) * 2 ^ fuel := by rw [pow_succ]; ring
        have hrec := ih (2 * r) (1 - label) (by omega) ⟨r, by ring⟩ hfuel'
        refine isContiguousFrom_append 0 (v - 2 * r) (v - r) _ _ hrec ?_
        unfold IsContiguousFrom
        refine ⟨rfl, by omega, ?_⟩
        unfold IsContiguousFrom
        refine ⟨rfl, by omega, ?_⟩
        unfold IsContiguousFrom
        omega

/-- **Exact contiguous partition theorem (`W2048` §3 & `check_blocks` lines 206–211)**:
For every even `h ≥ 2` and every `v : ℕ` (in particular `v = h * i`), `sortedBlocks v h`
forms an exact contiguous partition of `[0, v - h)`. -/
theorem sortedBlocks_contiguous {v h : ℕ} (hh : 2 ≤ h) (heven : Even h) :
    IsContiguousFrom 0 (sortedBlocks v h) (v - h) := by
  apply sortedBlocksAux_contiguous v v h 0 hh heven
  calc v < 2 ^ v := lt_two_pow_self v
    _ = 1 * 2 ^ v := by ring
    _ ≤ h * 2 ^ v := Nat.mul_le_mul_right (2 ^ v) (by omega)

/-- Every point `s < v - h` is covered by a unique block `[start, start + size)` in `blocks v h`,
and the union of block intervals equals `Finset.range (v - h)`. -/
theorem blocks_exact_interval_partition {v h : ℕ} (hh : 2 ≤ h) (heven : Even h) :
    ((blocks v h).foldr (fun b acc => Finset.Ico b.1 (b.1 + b.2.1) ∪ acc) ∅ =
      Finset.range (v - h)) ∧
    (∀ s < v - h, ∃! b, b ∈ blocks v h ∧ s ∈ Finset.Ico b.1 (b.1 + b.2.1)) := by
  have hcont := sortedBlocks_contiguous (v := v) hh heven
  have hperm := blocks_perm_sortedBlocks v h
  have hfold_contig : ∀ {a stop : ℕ} {L : List (ℕ × ℕ × ℕ)},
      IsContiguousFrom a L stop →
      L.foldr (fun b acc => Finset.Ico b.1 (b.1 + b.2.1) ∪ acc) ∅ = Finset.Ico a stop ∧
      (∀ s ∈ Finset.Ico a stop, ∃! b, b ∈ L ∧ s ∈ Finset.Ico b.1 (b.1 + b.2.1)) := by
    intro a stop L hL
    induction L generalizing a with
    | nil =>
      simp only [IsContiguousFrom] at hL
      subst hL
      simp
    | cons hd tl ih =>
      rcases hd with ⟨st, sz, col⟩
      rcases hL with ⟨rfl, hsz, hrest⟩
      rcases ih hrest with ⟨hunion, huniq⟩
      have hle : st + sz ≤ stop := isContiguousFrom_le hrest
      constructor
      · simp only [List.foldr_cons, hunion]
        ext x
        simp only [Finset.mem_union, Finset.mem_Ico]
        omega
      · intro s hs
        rw [Finset.mem_Ico] at hs
        by_cases hs_left : s < st + sz
        · refine ⟨(st, sz, col), ⟨List.mem_cons_self, Finset.mem_Ico.mpr ⟨hs.1, hs_left⟩⟩, ?_⟩
          rintro ⟨st', sz', col'⟩ ⟨hmem', hs'⟩
          rcases List.mem_cons.mp hmem' with hhead | htail
          · exact hhead
          · rcases mem_of_isContiguousFrom hrest htail with ⟨hge, _, _⟩
            rw [Finset.mem_Ico] at hs'
            omega
        · have hs_right : s ∈ Finset.Ico (st + sz) stop :=
            Finset.mem_Ico.mpr ⟨by omega, hs.2⟩
          rcases huniq s hs_right with ⟨b₀, ⟨hb₀_mem, hb₀_in⟩, hb₀_uniq⟩
          refine ⟨b₀, ⟨List.mem_cons_of_mem _ hb₀_mem, hb₀_in⟩, ?_⟩
          rintro ⟨st', sz', col'⟩ ⟨hmem', hs'⟩
          rcases List.mem_cons.mp hmem' with hhead | htail
          · simp only [Prod.mk.injEq] at hhead
            rcases hhead with ⟨rfl, rfl, rfl⟩
            rw [Finset.mem_Ico] at hs'
            dsimp only at hs'
            omega
          · exact hb₀_uniq _ ⟨htail, hs'⟩
  rcases hfold_contig hcont with ⟨hunion_sorted, huniq_sorted⟩
  constructor
  · have hperm_fold :
        (blocks v h).foldr (fun b acc => Finset.Ico b.1 (b.1 + b.2.1) ∪ acc) ∅ =
          (sortedBlocks v h).foldr (fun b acc => Finset.Ico b.1 (b.1 + b.2.1) ∪ acc) ∅ := by
      ext x
      have hmem_iff : ∀ L : List (ℕ × ℕ × ℕ),
          x ∈ L.foldr (fun b acc => Finset.Ico b.1 (b.1 + b.2.1) ∪ acc) ∅ ↔
            ∃ b ∈ L, x ∈ Finset.Ico b.1 (b.1 + b.2.1) := by
        intro L
        induction L with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]
      rw [hmem_iff, hmem_iff]
      exact ⟨fun ⟨b, hb, hx⟩ => ⟨b, hperm.subset hb, hx⟩,
        fun ⟨b, hb, hx⟩ => ⟨b, hperm.symm.subset hb, hx⟩⟩
    rw [hperm_fold, hunion_sorted, Nat.Ico_zero_eq_range]
  · intro s hs
    have hs_Ico : s ∈ Finset.Ico 0 (v - h) := Finset.mem_Ico.mpr ⟨Nat.zero_le s, hs⟩
    rcases huniq_sorted s hs_Ico with ⟨b₀, ⟨hb₀_mem, hb₀_in⟩, hb₀_uniq⟩
    refine ⟨b₀, ⟨hperm.symm.subset hb₀_mem, hb₀_in⟩, ?_⟩
    intro b ⟨hb_mem, hb_in⟩
    exact hb₀_uniq b ⟨hperm.subset hb_mem, hb_in⟩

private theorem mem_sortedBlocksAux_invariants
    (fuel v h r label : ℕ)
    (hh : 2 ≤ h) (heven_h : Even h)
    (hdvd_v : h ∣ v) (hdvd_r : h ∣ r) (hhr : h ≤ r) (hlabel : label < 2)
    {st sz col : ℕ} (hmem : (st, sz, col) ∈ sortedBlocksAux fuel v r label) :
    col < 5 ∧ h / 2 ≤ sz ∧ st + 2 * sz ≤ v ∧ (col < 4 → st + 2 * sz ≤ v - r / 2) := by
  induction fuel generalizing r label with
  | zero => simp [sortedBlocksAux] at hmem
  | succ fuel ih =>
    unfold sortedBlocksAux at hmem
    have heven_r : Even r := by
      rcases hdvd_r with ⟨q, rfl⟩
      rcases heven_h with ⟨k, rfl⟩
      exact ⟨k * q, by ring⟩
    have hr_half : 2 * (r / 2) = r := by
      rcases heven_r with ⟨k, rfl⟩
      omega
    by_cases h1 : v ≤ r
    · simp [h1] at hmem
    · simp only [h1, ↓reduceIte] at hmem
      by_cases h2 : v < 2 * r
      · simp only [h2, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩
        have hdvd_sub : h ∣ v - r := Nat.dvd_sub hdvd_v hdvd_r
        rcases hdvd_sub with ⟨q, hq⟩
        have hq_pos : 1 ≤ q := by
          rcases q with _ | q
          · omega
          · omega
        have hle_sub : h ≤ v - r := by
          rw [hq]
          exact le_mul_of_one_le_right (Nat.zero_le h) hq_pos
        refine ⟨by omega, le_trans (Nat.div_le_self h 2) hle_sub, by omega, ?_⟩
        intro hc
        omega
      · simp only [h2, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq] at hmem
        rcases hmem with hrec | hB0 | hB1
        · rcases ih (2 * r) (1 - label) (dvd_mul_of_dvd_right hdvd_r 2)
            (by omega) (by omega) hrec with ⟨hc5, hsz, h2sz, hcol4⟩
          refine ⟨hc5, hsz, h2sz, fun hc => ?_⟩
          have hprev := hcol4 hc
          omega
        · rcases hB0 with ⟨rfl, rfl, rfl⟩
          have hsz : h / 2 ≤ r / 2 := Nat.div_le_div_right hhr
          refine ⟨by omega, hsz, by omega, fun _ => by omega⟩
        · rcases hB1 with ⟨rfl, rfl, rfl⟩
          have hsz : h / 2 ≤ r / 2 := Nat.div_le_div_right hhr
          refine ⟨by omega, hsz, by omega, fun _ => by omega⟩

/-- **Block size, color, and bit-window containment (`W2048` §3 & `check_blocks` line 210)**:
For every even `h ≥ 2`, every grid multiple `v = h * i`, and every `(start, size, color) ∈ blocks v h`,
`color < 5`, `h / 2 ≤ size`, and `start + 2 * size ≤ v`. -/
theorem mem_blocks_bounds {h i start size color : ℕ}
    (hh : 2 ≤ h) (heven : Even h)
    (hmem : (start, size, color) ∈ blocks (h * i) h) :
    color < 5 ∧ h / 2 ≤ size ∧ start + 2 * size ≤ h * i := by
  have hmem' : (start, size, color) ∈ sortedBlocks (h * i) h :=
    (blocks_perm_sortedBlocks (h * i) h).subset hmem
  rcases mem_sortedBlocksAux_invariants (h * i) (h * i) h h 0 hh heven
    (dvd_mul_right h i) (dvd_refl h) (le_refl h) (by decide) hmem' with ⟨h1, h2, h3, _⟩
  exact ⟨h1, h2, h3⟩

/-- Key parity-alternation lemma for same-color disjointness: if a block of color `2 * label` or
`2 * label + 1` occurs inside the recursive call `sortedBlocksAux fuel v (2 * r) (1 - label)`, it
cannot be emitted at level `2 * r` (which only emits color `4` or `2 * (1 - label) + {0, 1}`), so
it comes from level `≥ 4 * r` and satisfies `st + 2 * sz ≤ v - 2 * r`. -/
private theorem mem_sortedBlocksAux_same_parity_upper
    (fuel v h r label : ℕ)
    (hh : 2 ≤ h) (heven_h : Even h)
    (hdvd_v : h ∣ v) (hdvd_r : h ∣ r) (hhr : h ≤ r) (hlabel : label < 2)
    {st sz col : ℕ}
    (hmem : (st, sz, col) ∈ sortedBlocksAux fuel v (2 * r) (1 - label))
    (hcol : col = 2 * label ∨ col = 2 * label + 1) :
    st + 2 * sz ≤ v - 2 * r := by
  rcases fuel with _ | fuel
  · simp [sortedBlocksAux] at hmem
  · unfold sortedBlocksAux at hmem
    by_cases h1 : v ≤ 2 * r
    · simp [h1] at hmem
    · simp only [h1, ↓reduceIte] at hmem
      by_cases h2 : v < 2 * (2 * r)
      · simp only [h2, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, _, rfl⟩
        omega
      · simp only [h2, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq] at hmem
        rcases hmem with hrec | hB0 | hB1
        · have hdvd_4r : h ∣ 2 * (2 * r) :=
            dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdvd_r 2) 2
          rcases mem_sortedBlocksAux_invariants fuel v h (2 * (2 * r)) (1 - (1 - label))
            hh heven_h hdvd_v hdvd_4r (by omega) (by omega) hrec with ⟨_, _, _, hcol4⟩
          have hc_lt4 : col < 4 := by omega
          have hbound := hcol4 hc_lt4
          have hdiv : 2 * (2 * r) / 2 = 2 * r := by omega
          simpa [hdiv] using hbound
        · rcases hB0 with ⟨_, _, rfl⟩
          omega
        · rcases hB1 with ⟨_, _, rfl⟩
          omega

private theorem sortedBlocksAux_pairwise_disjoint
    (fuel v h r label : ℕ)
    (hh : 2 ≤ h) (heven_h : Even h)
    (hdvd_v : h ∣ v) (hdvd_r : h ∣ r) (hhr : h ≤ r) (hlabel : label < 2)
    (hfuel : v < r * 2 ^ fuel) :
    List.Pairwise
      (fun p q => p.1 < q.1 ∧ (p.2.2 = q.2.2 → p.1 + 2 * p.2.1 ≤ q.1))
      (sortedBlocksAux fuel v r label) := by
  induction fuel generalizing r label with
  | zero => simp [sortedBlocksAux]
  | succ fuel ih =>
    unfold sortedBlocksAux
    have heven_r : Even r := by
      rcases hdvd_r with ⟨q, rfl⟩
      rcases heven_h with ⟨k, rfl⟩
      exact ⟨k * q, by ring⟩
    have hr_half : 2 * (r / 2) = r := by
      rcases heven_r with ⟨k, rfl⟩
      omega
    by_cases h1 : v ≤ r
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : v < 2 * r
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        have hfuel' : v < (2 * r) * 2 ^ fuel := by
          calc v < r * 2 ^ (fuel + 1) := hfuel
            _ = (2 * r) * 2 ^ fuel := by rw [pow_succ]; ring
        have hdvd_2r : h ∣ 2 * r := dvd_mul_of_dvd_right hdvd_r 2
        have hrec_pw := ih (2 * r) (1 - label) hdvd_2r (by omega) (by omega) hfuel'
        have hrec_cont := sortedBlocksAux_contiguous fuel v (2 * r) (1 - label)
          (by omega) ⟨r, by ring⟩ hfuel'
        rw [List.pairwise_append]
        refine ⟨hrec_pw, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨?_, List.pairwise_singleton _ _⟩
          intro q hq
          rw [List.mem_singleton] at hq
          subst hq
          dsimp only
          exact ⟨by omega, fun heq => by omega⟩
        · intro p hp q hq
          rcases p with ⟨st, sz, col⟩
          rcases mem_of_isContiguousFrom hrec_cont hp with ⟨_, hsz_pos, hst_end⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · dsimp only
            refine ⟨by omega, fun hcol => ?_⟩
            exact mem_sortedBlocksAux_same_parity_upper fuel v h r label
              hh heven_h hdvd_v hdvd_r hhr hlabel hp (Or.inl hcol)
          · dsimp only
            refine ⟨by omega, fun hcol => ?_⟩
            have hle := mem_sortedBlocksAux_same_parity_upper fuel v h r label
              hh heven_h hdvd_v hdvd_r hhr hlabel hp (Or.inr hcol)
            omega

/-- Helper: in any list with `List.Pairwise` satisfying `p.1 < q.1 ∧ P p q`, any two elements
`p, q ∈ L` with `p.1 < q.1` satisfy `P p q`. -/
private theorem pairwise_of_lt_fst {α : Type*} {f : α → ℕ} {P : α → α → Prop}
    {L : List α} (hpw : List.Pairwise (fun p q => f p < f q ∧ P p q) L)
    {p q : α} (hp : p ∈ L) (hq : q ∈ L) (hlt : f p < f q) :
    P p q := by
  induction L with
  | nil => cases hp
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hrel, htl⟩
    rcases List.mem_cons.mp hp with rfl | hp_tl
    · rcases List.mem_cons.mp hq with rfl | hq_tl
      · omega
      · exact (hrel q hq_tl).2
    · rcases List.mem_cons.mp hq with rfl | hq_tl
      · have hgt := (hrel p hp_tl).1
        omega
      · exact ih htl hp_tl hq_tl

/-- **Same-color bit-support disjointness (`W2048` §3 & `check_blocks` lines 212–213)**:
For every even `h ≥ 2`, every grid multiple `v = h * i`, and any two blocks
`(a, r, c) ∈ blocks v h` and `(b, s, d) ∈ blocks v h` with `a < b` and `c = d`, we have
`a + 2 * r ≤ b`. -/
theorem blocks_same_color_bit_support_disjoint
    {h i a r c b s d : ℕ}
    (hh : 2 ≤ h) (heven : Even h)
    (ha : (a, r, c) ∈ blocks (h * i) h)
    (hb : (b, s, d) ∈ blocks (h * i) h)
    (hab : a < b) (hcd : c = d) :
    a + 2 * r ≤ b := by
  have hperm := blocks_perm_sortedBlocks (h * i) h
  have ha' : (a, r, c) ∈ sortedBlocks (h * i) h := hperm.subset ha
  have hb' : (b, s, d) ∈ sortedBlocks (h * i) h := hperm.subset hb
  have hfuel : h * i < h * 2 ^ (h * i) := by
    calc h * i < 2 ^ (h * i) := lt_two_pow_self (h * i)
      _ = 1 * 2 ^ (h * i) := by ring
      _ ≤ h * 2 ^ (h * i) := Nat.mul_le_mul_right _ (by omega)
  have hpw := sortedBlocksAux_pairwise_disjoint (h * i) (h * i) h h 0
    hh heven (dvd_mul_right h i) (dvd_refl h) (le_refl h) (by decide) hfuel
  exact pairwise_of_lt_fst (f := Prod.fst)
    (P := fun p q => p.2.2 = q.2.2 → p.1 + 2 * p.2.1 ≤ q.1)
    hpw ha' hb' hab hcd

/-- Disjointness of the `2 * size` bit windows `[a, a + 2 * r)` and `[b, b + 2 * s)` for any two
distinct blocks of the same color in `blocks (h * i) h`. -/
theorem blocks_same_color_Ico_disjoint
    {h i a r c b s : ℕ}
    (hh : 2 ≤ h) (heven : Even h)
    (ha : (a, r, c) ∈ blocks (h * i) h)
    (hb : (b, s, c) ∈ blocks (h * i) h)
    (hne : (a, r, c) ≠ (b, s, c)) :
    Disjoint (Finset.Ico a (a + 2 * r)) (Finset.Ico b (b + 2 * s)) := by
  have hperm := blocks_perm_sortedBlocks (h * i) h
  have ha' : (a, r, c) ∈ sortedBlocks (h * i) h := hperm.subset ha
  have hb' : (b, s, c) ∈ sortedBlocks (h * i) h := hperm.subset hb
  have hcont := sortedBlocks_contiguous (v := h * i) hh heven
  have hne_fst : a ≠ b := by
    intro hab_eq
    subst hab_eq
    rcases mem_of_isContiguousFrom hcont ha' with ⟨_, hr_pos, ha_end⟩
    rcases mem_of_isContiguousFrom hcont hb' with ⟨_, hs_pos, _⟩
    have ha_lt : a < h * i - h := by omega
    rcases (blocks_exact_interval_partition (v := h * i) hh heven).2 a ha_lt with ⟨b₀, _, huniq⟩
    have ha_in1 : a ∈ Finset.Ico (a, r, c).1 ((a, r, c).1 + (a, r, c).2.1) := by
      dsimp only
      exact Finset.mem_Ico.mpr ⟨le_refl a, by omega⟩
    have ha_in2 : a ∈ Finset.Ico (a, s, c).1 ((a, s, c).1 + (a, s, c).2.1) := by
      dsimp only
      exact Finset.mem_Ico.mpr ⟨le_refl a, by omega⟩
    have h1 := huniq (a, r, c) ⟨ha, ha_in1⟩
    have h2 := huniq (a, s, c) ⟨hb, ha_in2⟩
    exact hne (h1.trans h2.symm)
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_Ico] at hx1 hx2
  rcases lt_or_gt_of_ne hne_fst with hab | hba
  · have h := blocks_same_color_bit_support_disjoint hh heven ha hb hab rfl
    omega
  · have h := blocks_same_color_bit_support_disjoint hh heven hb ha hba rfl
    omega

/-- **Age rounding (`W2048` §3 line 81 & `check_blocks` lines 214–215)**:
For every integer observation date `u ∈ [v, v + h)` (`h > 0`), `(u : ℤ) - 2 * (h : ℤ) <
max 0 ((v : ℤ) - (h : ℤ))`, and every launch `s` of age `u - s ≥ 2 * h` (`s + 2 * h ≤ u`) lies
strictly inside `[0, v - h)`. -/
theorem age_launch_lt_block_end_int {v h u : ℕ} (_hh : 0 < h) (_hvu : v ≤ u) (huv : u < v + h) :
    (u : ℤ) - 2 * (h : ℤ) < max 0 ((v : ℤ) - (h : ℤ)) := by
  have hlt : (u : ℤ) - 2 * (h : ℤ) < (v : ℤ) - (h : ℤ) := by omega
  exact lt_of_lt_of_le hlt (le_max_right 0 _)

theorem age_launch_mem_block_range {v h u s : ℕ}
    (_hvu : v ≤ u) (huv : u < v + h) (hage : s + 2 * h ≤ u) :
    s ∈ Finset.range (v - h) := by
  rw [Finset.mem_range]
  omega

private theorem sortedBlocksAux_length_le (fuel v r label : ℕ) (hr : 0 < r) :
    (sortedBlocksAux fuel v r label).length ≤ 2 * Nat.log 2 (v / r) + 1 := by
  induction fuel generalizing r label with
  | zero => simp [sortedBlocksAux]
  | succ fuel ih =>
    unfold sortedBlocksAux
    by_cases h1 : v ≤ r
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : v < 2 * r
      · simp [h2]
      · simp only [h2, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
        have hq2 : 2 ≤ v / r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
        have hdiv : v / (2 * r) = (v / r) / 2 := by
          rw [mul_comm, ← Nat.div_div_eq_div_mul]
        have hlog : Nat.log 2 (v / r) = Nat.log 2 ((v / r) / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by decide : 1 < 2) hq2
        have hrec := ih (2 * r) (1 - label) (by omega)
        rw [hdiv] at hrec
        omega

/-- **Logarithmic block count bound (`W2048` §3 line 91)**:
For every `h > 0` and `v : ℕ`, `(blocks v h).length ≤ 2 * Nat.log 2 (v / h) + 2` (in fact
`≤ 2 * Nat.log 2 (v / h) + 1`). -/
theorem blocks_length_le_log2 {v h : ℕ} (hh : 0 < h) :
    (blocks v h).length ≤ 2 * Nat.log 2 (v / h) + 2 := by
  rw [(blocks_perm_sortedBlocks v h).length_eq]
  exact le_trans (sortedBlocksAux_length_le v v h 0 hh) (by omega)

/-- Real-logarithm form of the block count bound: for `0 < h ≤ v`,
`((blocks v h).length : ℝ) ≤ 2 * (Real.log (v / h) / Real.log 2) + 2`. -/
theorem blocks_length_le_real_log {v h : ℕ} (hh : 0 < h) (hvh : h ≤ v) :
    ((blocks v h).length : ℝ) ≤ 2 * (Real.log ((v : ℝ) / (h : ℝ)) / Real.log 2) + 2 := by
  have hnat : (blocks v h).length ≤ 2 * Nat.log 2 (v / h) + 2 := blocks_length_le_log2 hh
  have hq_pos : 0 < v / h := Nat.div_pos hvh hh
  have hpow_nat : 2 ^ Nat.log 2 (v / h) ≤ v / h := Nat.pow_log_le_self 2 (ne_of_gt hq_pos)
  have hpow_real : (2 : ℝ) ^ Nat.log 2 (v / h) ≤ (v : ℝ) / (h : ℝ) := by
    have h1 : ((2 ^ Nat.log 2 (v / h) : ℕ) : ℝ) ≤ ((v / h : ℕ) : ℝ) := by exact_mod_cast hpow_nat
    have h2 : ((v / h : ℕ) : ℝ) ≤ (v : ℝ) / (h : ℝ) :=
      Nat.cast_div_le (m := v) (n := h)
    simpa using le_trans h1 h2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : (Nat.log 2 (v / h) : ℝ) ≤ Real.log ((v : ℝ) / (h : ℝ)) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 (v / h) := by positivity
    have hlog := Real.log_le_log hpow_pos hpow_real
    rwa [Real.log_pow] at hlog
  have hcast : ((blocks v h).length : ℝ) ≤ 2 * (Nat.log 2 (v / h) : ℝ) + 2 := by
    exact_mod_cast hnat
  linarith

/-- Truncating each block count at `k` preserves the event that their sum is at least `k`
(`W2048` §3 line 91). -/
theorem sum_min_ge_iff {ι : Type*} (B : Finset ι) (X : ι → ℕ) (k : ℕ) :
    k ≤ ∑ b ∈ B, min (X b) k ↔ k ≤ ∑ b ∈ B, X b := by
  constructor
  · intro h
    exact le_trans h (sum_le_sum fun b _ => Nat.min_le_left (X b) k)
  · intro h
    by_cases hex : ∃ b ∈ B, k ≤ X b
    · rcases hex with ⟨b₀, hb₀, hkb₀⟩
      have hmin : min (X b₀) k = k := Nat.min_eq_right hkb₀
      calc k = min (X b₀) k := hmin.symm
        _ ≤ ∑ b ∈ B, min (X b) k :=
            Finset.single_le_sum (f := fun b => min (X b) k) (fun b _ => Nat.zero_le _) hb₀
    · have hall : ∀ b ∈ B, min (X b) k = X b := by
        intro b hb
        have hlt : X b < k := by
          by_contra hge
          exact hex ⟨b, hb, Nat.le_of_not_lt hge⟩
        exact Nat.min_eq_left (le_of_lt hlt)
      rwa [sum_congr rfl hall]

/-- **5-color pigeonhole principle (`W2048` §3 line 91)**:
If `k ≤ ∑_{c < 5} S c`, then some color `c ∈ {0, 1, 2, 3, 4}` satisfies `k / 5 ≤ S c`. -/
theorem five_color_pigeonhole {S : ℕ → ℝ} {k : ℝ}
    (hk : k ≤ ∑ c ∈ Finset.range 5, S c) :
    ∃ c ∈ Finset.range 5, k / 5 ≤ S c := by
  by_contra hno
  have hall : ∀ c ∈ Finset.range 5, S c < k / 5 := by
    intro c hc
    by_contra hge
    exact hno ⟨c, hc, not_lt.mp hge⟩
  have hlt : ∑ c ∈ Finset.range 5, S c < ∑ _c ∈ Finset.range 5, (k / 5) :=
    Finset.sum_lt_sum_of_nonempty (by simp) hall
  have hconst : (∑ _c ∈ Finset.range 5, (k / 5)) = k := by
    simp
    ring
  linarith

/-- **5-color Chernoff upper bound at one grid point (`W2048` §3 Eq. (94))**:
If a block set `B` of size `≤ M` is 5-colored by `col : β → ℕ` (`col b < 5`) and each color sum
`S_c ω = ∑_{b ∈ B, col b = c} Y b ω` has MGF bounded by `C₄ ^ (#B_c)` (`1 ≤ C₄`, `0 ≤ θ`), then
`P(k ≤ ∑_{b ∈ B} Y b) ≤ 5 * exp(-θ * k / 5) * C₄ ^ M`. -/
theorem five_color_chernoff_bound {Ω β : Type*} [DecidableEq β]
    (Ω_set : Finset Ω) (μ : Ω → ℝ) (hμ : ∀ ω ∈ Ω_set, 0 ≤ μ ω)
    (B : Finset β) (col : β → ℕ) (hcol : ∀ b ∈ B, col b < 5)
    (Y : β → Ω → ℝ)
    {θ k C₄ : ℝ} {M : ℕ}
    (hθ : 0 ≤ θ) (hC₄ : 1 ≤ C₄) (hM : B.card ≤ M)
    [DecidablePred (fun ω => k ≤ ∑ b ∈ B, Y b ω)]
    (hmgf : ∀ c ∈ Finset.range 5,
      ∑ ω ∈ Ω_set, μ ω * Real.exp (θ * ∑ b ∈ B.filter (fun b => col b = c), Y b ω) ≤
        C₄ ^ (B.filter (fun b => col b = c)).card) :
    (∑ ω ∈ Ω_set.filter (fun ω => k ≤ ∑ b ∈ B, Y b ω), μ ω) ≤
      5 * Real.exp (-θ * k / 5) * C₄ ^ M := by
  let S_col : ℕ → Ω → ℝ := fun c ω => ∑ b ∈ B.filter (fun b => col b = c), Y b ω
  have hpart : ∀ ω, ∑ b ∈ B, Y b ω = ∑ c ∈ Finset.range 5, S_col c ω := by
    intro ω
    symm
    simpa [S_col] using (Finset.sum_fiberwise_of_maps_to
      (s := B) (t := Finset.range 5) (g := col)
      (fun b hb => Finset.mem_range.mpr (hcol b hb)) (fun b => Y b ω))
  have hmarkov : ∀ c ∈ Finset.range 5,
      (∑ ω ∈ Ω_set, if k / 5 ≤ S_col c ω then μ ω else 0) ≤
        Real.exp (-θ * k / 5) * C₄ ^ M := by
    intro c hc
    have hexp_pos : 0 < Real.exp (θ * (k / 5)) := Real.exp_pos _
    have hstep1 :
        Real.exp (θ * (k / 5)) * (∑ ω ∈ Ω_set, if k / 5 ≤ S_col c ω then μ ω else 0) ≤
          ∑ ω ∈ Ω_set, μ ω * Real.exp (θ * S_col c ω) := by
      rw [mul_sum]
      refine sum_le_sum fun ω hω => ?_
      by_cases hge : k / 5 ≤ S_col c ω
      · simp only [hge, ↓reduceIte]
        calc Real.exp (θ * (k / 5)) * μ ω
            = μ ω * Real.exp (θ * (k / 5)) := mul_comm _ _
          _ ≤ μ ω * Real.exp (θ * S_col c ω) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge hθ)) (hμ ω hω)
      · simp only [hge, ↓reduceIte, mul_zero]
        exact mul_nonneg (hμ ω hω) (le_of_lt (Real.exp_pos _))
    have hcard_le : (B.filter (fun b => col b = c)).card ≤ M :=
      le_trans (Finset.card_filter_le B _) hM
    have hpow_le : C₄ ^ (B.filter (fun b => col b = c)).card ≤ C₄ ^ M :=
      pow_le_pow_right₀ hC₄ hcard_le
    have hstep2 :
        Real.exp (θ * (k / 5)) * (∑ ω ∈ Ω_set, if k / 5 ≤ S_col c ω then μ ω else 0) ≤
          C₄ ^ M :=
      le_trans hstep1 (le_trans (hmgf c hc) hpow_le)
    calc (∑ ω ∈ Ω_set, if k / 5 ≤ S_col c ω then μ ω else 0)
        = Real.exp (-θ * k / 5) *
            (Real.exp (θ * (k / 5)) * (∑ ω ∈ Ω_set, if k / 5 ≤ S_col c ω then μ ω else 0)) := by
            rw [← mul_assoc, ← Real.exp_add]
            have hzero : -θ * k / 5 + θ * (k / 5) = 0 := by ring
            rw [hzero, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-θ * k / 5) * C₄ ^ M :=
            mul_le_mul_of_nonneg_left hstep2 (le_of_lt (Real.exp_pos _))
  have hunion :
      (∑ ω ∈ Ω_set.filter (fun ω => k ≤ ∑ b ∈ B, Y b ω), μ ω) ≤
        ∑ c ∈ Finset.range 5, (∑ ω ∈ Ω_set, if k / 5 ≤ S_col c ω then μ ω else 0) := by
    rw [sum_filter, sum_comm]
    refine sum_le_sum fun ω hω => ?_
    by_cases hk_sum : k ≤ ∑ b ∈ B, Y b ω
    · simp only [hk_sum, ↓reduceIte]
      rw [hpart ω] at hk_sum
      rcases five_color_pigeonhole hk_sum with ⟨c₀, hc₀, hsc₀⟩
      calc μ ω = (if k / 5 ≤ S_col c₀ ω then μ ω else 0) := by simp [hsc₀]
        _ ≤ ∑ c ∈ Finset.range 5, (if k / 5 ≤ S_col c ω then μ ω else 0) :=
            Finset.single_le_sum
              (f := fun c => if k / 5 ≤ S_col c ω then μ ω else 0)
              (fun c _ => by split_ifs <;> [exact hμ ω hω; exact le_refl 0]) hc₀
    · simp only [hk_sum, ↓reduceIte]
      exact sum_nonneg fun c _ => by split_ifs <;> [exact hμ ω hω; exact le_refl 0]
  calc (∑ ω ∈ Ω_set.filter (fun ω => k ≤ ∑ b ∈ B, Y b ω), μ ω)
      ≤ ∑ c ∈ Finset.range 5, (∑ ω ∈ Ω_set, if k / 5 ≤ S_col c ω then μ ω else 0) := hunion
    _ ≤ ∑ _c ∈ Finset.range 5, (Real.exp (-θ * k / 5) * C₄ ^ M) :=
        sum_le_sum fun c hc => hmarkov c hc
    _ = 5 * Real.exp (-θ * k / 5) * C₄ ^ M := by simp; ring

/-- **Grid union and small-`η` exponential decay (`W2048` §3 lines 94–98)**:
Summing `5 * exp(-θ * k / 5) * exp(log C₄ * C₅ * (1 + η * k))` over `G ≤ C_grid * exp(η * k)` grid
points plus the exceptional sign-alignment event `C_exc * exp(-c₃ * k)` yields `C₀ * exp(-c₆ * k)`
with `c₆ = min c₃ (θ / 5 - η * (1 + C₅ * log C₄)) > 0` whenever `η * (1 + C₅ * log C₄) < θ / 5`. -/
theorem grid_union_exp_upper_bound
    {θ η C₄ C₅ C_grid C_exc c₃ k : ℝ} {G : ℕ}
    (hC₄ : 1 ≤ C₄) (hC_grid : 0 ≤ C_grid) (hC_exc : 0 ≤ C_exc)
    (hG : (G : ℝ) ≤ C_grid * Real.exp (η * k))
    (hη_small : η * (1 + C₅ * Real.log C₄) < θ / 5)
    (hc₃ : 0 < c₃) (hk : 0 ≤ k) :
    let c₆ := min c₃ (θ / 5 - η * (1 + C₅ * Real.log C₄))
    0 < c₆ ∧
    (G : ℝ) * (5 * Real.exp (-θ * k / 5) * Real.exp (Real.log C₄ * (C₅ * (1 + η * k)))) +
        C_exc * Real.exp (-c₃ * k) ≤
      (5 * C_grid * Real.exp (Real.log C₄ * C₅) + C_exc) * Real.exp (-c₆ * k) := by
  intro c₆
  have hc₆_pos : 0 < c₆ := lt_min hc₃ (sub_pos.mpr hη_small)
  refine ⟨hc₆_pos, ?_⟩
  have hc₆_le1 : c₆ ≤ c₃ := min_le_left _ _
  have hc₆_le2 : c₆ ≤ θ / 5 - η * (1 + C₅ * Real.log C₄) := min_le_right _ _
  have hterm_pos : 0 ≤ 5 * Real.exp (-θ * k / 5) * Real.exp (Real.log C₄ * (C₅ * (1 + η * k))) :=
    by positivity
  have h1 :
      (G : ℝ) * (5 * Real.exp (-θ * k / 5) * Real.exp (Real.log C₄ * (C₅ * (1 + η * k)))) ≤
        (5 * C_grid * Real.exp (Real.log C₄ * C₅)) * Real.exp (-c₆ * k) := by
    calc (G : ℝ) * (5 * Real.exp (-θ * k / 5) * Real.exp (Real.log C₄ * (C₅ * (1 + η * k))))
        ≤ (C_grid * Real.exp (η * k)) *
            (5 * Real.exp (-θ * k / 5) * Real.exp (Real.log C₄ * (C₅ * (1 + η * k)))) :=
            mul_le_mul_of_nonneg_right hG hterm_pos
      _ = (5 * C_grid * Real.exp (Real.log C₄ * C₅)) *
            Real.exp (-(θ / 5 - η * (1 + C₅ * Real.log C₄)) * k) := by
            have hexp :
                Real.exp (η * k) * Real.exp (-θ * k / 5) *
                  Real.exp (Real.log C₄ * (C₅ * (1 + η * k))) =
                Real.exp (Real.log C₄ * C₅) *
                  Real.exp (-(θ / 5 - η * (1 + C₅ * Real.log C₄)) * k) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1
              ring
            calc (C_grid * Real.exp (η * k)) *
                  (5 * Real.exp (-θ * k / 5) * Real.exp (Real.log C₄ * (C₅ * (1 + η * k))))
                = 5 * C_grid * (Real.exp (η * k) * Real.exp (-θ * k / 5) *
                    Real.exp (Real.log C₄ * (C₅ * (1 + η * k)))) := by ring
              _ = (5 * C_grid * Real.exp (Real.log C₄ * C₅)) *
                    Real.exp (-(θ / 5 - η * (1 + C₅ * Real.log C₄)) * k) := by
                    rw [hexp]; ring
      _ ≤ (5 * C_grid * Real.exp (Real.log C₄ * C₅)) * Real.exp (-c₆ * k) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            nlinarith
  have h2 : C_exc * Real.exp (-c₃ * k) ≤ C_exc * Real.exp (-c₆ * k) := by
    apply mul_le_mul_of_nonneg_left _ hC_exc
    apply Real.exp_le_exp.mpr
    nlinarith
  have _ := hC₄
  linarith

/-- **Finite weighted Cauchy–Schwarz inequality (`W2048` §3 line 99)**:
`(∑ ω, μ ω * (f ω * g ω)) ^ 2 ≤ (∑ ω, μ ω * f ω ^ 2) * (∑ ω, μ ω * g ω ^ 2)`. -/
theorem weighted_cauchy_schwarz {Ω : Type*}
    (S : Finset Ω) (μ f g : Ω → ℝ) (hμ : ∀ ω ∈ S, 0 ≤ μ ω) :
    (∑ ω ∈ S, μ ω * (f ω * g ω)) ^ 2 ≤
      (∑ ω ∈ S, μ ω * f ω ^ 2) * (∑ ω ∈ S, μ ω * g ω ^ 2) := by
  have hnonneg :
      0 ≤ ∑ x ∈ S, ∑ y ∈ S, μ x * μ y * (f x * g y - f y * g x) ^ 2 :=
    sum_nonneg fun x hx => sum_nonneg fun y hy =>
      mul_nonneg (mul_nonneg (hμ x hx) (hμ y hy)) (sq_nonneg _)
  have hid :
      (∑ x ∈ S, ∑ y ∈ S, μ x * μ y * (f x * g y - f y * g x) ^ 2) =
        2 * ((∑ x ∈ S, μ x * f x ^ 2) * (∑ y ∈ S, μ y * g y ^ 2) -
          (∑ x ∈ S, μ x * (f x * g x)) ^ 2) := by
    have hsplit :
        ∀ x y, μ x * μ y * (f x * g y - f y * g x) ^ 2 =
          (μ x * f x ^ 2) * (μ y * g y ^ 2) -
            2 * ((μ x * (f x * g x)) * (μ y * (f y * g y))) +
            (μ x * g x ^ 2) * (μ y * f y ^ 2) := fun x y => by ring
    simp_rw [hsplit, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
    ring
  linarith

/-- Square-root form of finite weighted Cauchy–Schwarz. -/
theorem weighted_cauchy_schwarz_sqrt {Ω : Type*}
    (S : Finset Ω) (μ f g : Ω → ℝ) (hμ : ∀ ω ∈ S, 0 ≤ μ ω) :
    ∑ ω ∈ S, μ ω * (f ω * g ω) ≤
      Real.sqrt (∑ ω ∈ S, μ ω * f ω ^ 2) * Real.sqrt (∑ ω ∈ S, μ ω * g ω ^ 2) := by
  have hcs := weighted_cauchy_schwarz S μ f g hμ
  have hAf : 0 ≤ ∑ ω ∈ S, μ ω * f ω ^ 2 :=
    sum_nonneg fun ω hω => mul_nonneg (hμ ω hω) (sq_nonneg _)
  rw [← Real.sqrt_mul hAf]
  calc ∑ ω ∈ S, μ ω * (f ω * g ω)
      ≤ |∑ ω ∈ S, μ ω * (f ω * g ω)| := le_abs_self _
    _ = Real.sqrt ((∑ ω ∈ S, μ ω * (f ω * g ω)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ ω ∈ S, μ ω * f ω ^ 2) * (∑ ω ∈ S, μ ω * g ω ^ 2)) :=
        Real.sqrt_le_sqrt hcs

/-- **`W2014` Cauchy–Schwarz band-sum transport upper bound (`W2048` §3 line 99 → Eq. (1) upper)**:
If on each band `m`, `ν_m(E_m)` is transported against the fair word law via weight `W_m` on `F_m`
with `E_fair[W_m^2] ≤ M₂ * s_m^2`, `P_fair(F_m) ≤ C₀ * exp(-c₆ * k_m)`, and `∑_m s_m ≤ S`, then for
every `0 ≤ c ≤ c₆ / 2`, `∑_m exp(c * k_m) * ν_m ≤ (√M₂ * √C₀) * S`. -/
theorem band_sum_transport_upper {ι Ω : Type*}
    (Bands : Finset ι)
    (Ω_set : ι → Finset Ω) (μ : ι → Ω → ℝ) (hμ : ∀ m ∈ Bands, ∀ ω ∈ Ω_set m, 0 ≤ μ m ω)
    (W : ι → Ω → ℝ)
    (F : ι → Ω → Prop) [∀ m, DecidablePred (F m)]
    (ν k_band s_band : ι → ℝ)
    {M₂ C₀ c₆ c S : ℝ}
    (hM₂ : 0 ≤ M₂) (hC₀ : 0 ≤ C₀) (hc : c ≤ c₆ / 2)
    (hk : ∀ m ∈ Bands, 0 ≤ k_band m)
    (hs : ∀ m ∈ Bands, 0 ≤ s_band m)
    (hS : ∑ m ∈ Bands, s_band m ≤ S)
    (htransport : ∀ m ∈ Bands,
      ν m ≤ ∑ ω ∈ Ω_set m, μ m ω * (W m ω * (if F m ω then (1 : ℝ) else 0)))
    (hL2 : ∀ m ∈ Bands, ∑ ω ∈ Ω_set m, μ m ω * (W m ω) ^ 2 ≤ M₂ * (s_band m) ^ 2)
    (hfair : ∀ m ∈ Bands,
      (∑ ω ∈ (Ω_set m).filter (F m), μ m ω) ≤ C₀ * Real.exp (-c₆ * k_band m)) :
    ∑ m ∈ Bands, Real.exp (c * k_band m) * ν m ≤ (Real.sqrt M₂ * Real.sqrt C₀) * S := by
  have hper_band : ∀ m ∈ Bands,
      Real.exp (c * k_band m) * ν m ≤ (Real.sqrt M₂ * Real.sqrt C₀) * s_band m := by
    intro m hm
    have hcs := weighted_cauchy_schwarz_sqrt (Ω_set m) (μ m) (W m)
      (fun ω => if F m ω then (1 : ℝ) else 0) (hμ m hm)
    have hind_sq :
        (∑ ω ∈ Ω_set m, μ m ω * (if F m ω then (1 : ℝ) else 0) ^ 2) =
          ∑ ω ∈ (Ω_set m).filter (F m), μ m ω := by
      rw [sum_filter]
      refine sum_congr rfl fun ω _ => ?_
      split_ifs <;> ring
    have hW_sqrt :
        Real.sqrt (∑ ω ∈ Ω_set m, μ m ω * (W m ω) ^ 2) ≤ Real.sqrt M₂ * s_band m := by
      calc Real.sqrt (∑ ω ∈ Ω_set m, μ m ω * (W m ω) ^ 2)
          ≤ Real.sqrt (M₂ * (s_band m) ^ 2) := Real.sqrt_le_sqrt (hL2 m hm)
        _ = Real.sqrt M₂ * Real.sqrt ((s_band m) ^ 2) := Real.sqrt_mul hM₂ _
        _ = Real.sqrt M₂ * s_band m := by rw [Real.sqrt_sq (hs m hm)]
    have hF_sqrt :
        Real.sqrt (∑ ω ∈ (Ω_set m).filter (F m), μ m ω) ≤
          Real.sqrt C₀ * Real.exp (-c₆ * k_band m / 2) := by
      calc Real.sqrt (∑ ω ∈ (Ω_set m).filter (F m), μ m ω)
          ≤ Real.sqrt (C₀ * Real.exp (-c₆ * k_band m)) := Real.sqrt_le_sqrt (hfair m hm)
        _ = Real.sqrt C₀ * Real.sqrt (Real.exp (-c₆ * k_band m)) := Real.sqrt_mul hC₀ _
        _ = Real.sqrt C₀ * Real.exp (-c₆ * k_band m / 2) := by
            congr 1
            have hexp_sq : Real.exp (-c₆ * k_band m) = (Real.exp (-c₆ * k_band m / 2)) ^ 2 := by
              rw [sq, ← Real.exp_add]
              congr 1
              ring
            rw [hexp_sq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
    have hν_le : ν m ≤ (Real.sqrt M₂ * s_band m) * (Real.sqrt C₀ * Real.exp (-c₆ * k_band m / 2)) := by
      rw [hind_sq] at hcs
      have h1 := le_trans (htransport m hm) hcs
      have h2 := mul_le_mul hW_sqrt hF_sqrt (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (hs m hm))
      exact le_trans h1 h2
    have hexp_prod : Real.exp (c * k_band m) * Real.exp (-c₆ * k_band m / 2) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have hkm := hk m hm
      nlinarith
    calc Real.exp (c * k_band m) * ν m
        ≤ Real.exp (c * k_band m) *
            ((Real.sqrt M₂ * s_band m) * (Real.sqrt C₀ * Real.exp (-c₆ * k_band m / 2))) :=
          mul_le_mul_of_nonneg_left hν_le (le_of_lt (Real.exp_pos _))
      _ = (Real.sqrt M₂ * Real.sqrt C₀ * s_band m) *
            (Real.exp (c * k_band m) * Real.exp (-c₆ * k_band m / 2)) := by ring
      _ ≤ (Real.sqrt M₂ * Real.sqrt C₀ * s_band m) * 1 :=
          mul_le_mul_of_nonneg_left hexp_prod
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hs m hm))
      _ = (Real.sqrt M₂ * Real.sqrt C₀) * s_band m := by ring
  calc ∑ m ∈ Bands, Real.exp (c * k_band m) * ν m
      ≤ ∑ m ∈ Bands, (Real.sqrt M₂ * Real.sqrt C₀) * s_band m :=
        sum_le_sum fun m hm => hper_band m hm
    _ = (Real.sqrt M₂ * Real.sqrt C₀) * ∑ m ∈ Bands, s_band m := (mul_sum _ _ _).symm
    _ ≤ (Real.sqrt M₂ * Real.sqrt C₀) * S :=
        mul_le_mul_of_nonneg_left hS (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Uniform-`k` specialization of the band-sum upper bound (`W2048` Eq. (2) upper):
`∑_m ν_m(E_m(k)) ≤ (√M₂ * √C₀) * exp(-c * k) * S`. -/
theorem band_sum_transport_upper_uniform {ι Ω : Type*}
    (Bands : Finset ι)
    (Ω_set : ι → Finset Ω) (μ : ι → Ω → ℝ) (hμ : ∀ m ∈ Bands, ∀ ω ∈ Ω_set m, 0 ≤ μ m ω)
    (W : ι → Ω → ℝ)
    (F : ι → Ω → Prop) [∀ m, DecidablePred (F m)]
    (ν s_band : ι → ℝ)
    {M₂ C₀ c₆ c k S : ℝ}
    (hM₂ : 0 ≤ M₂) (hC₀ : 0 ≤ C₀) (hc : c ≤ c₆ / 2) (hk : 0 ≤ k)
    (hs : ∀ m ∈ Bands, 0 ≤ s_band m)
    (hS : ∑ m ∈ Bands, s_band m ≤ S)
    (htransport : ∀ m ∈ Bands,
      ν m ≤ ∑ ω ∈ Ω_set m, μ m ω * (W m ω * (if F m ω then (1 : ℝ) else 0)))
    (hL2 : ∀ m ∈ Bands, ∑ ω ∈ Ω_set m, μ m ω * (W m ω) ^ 2 ≤ M₂ * (s_band m) ^ 2)
    (hfair : ∀ m ∈ Bands,
      (∑ ω ∈ (Ω_set m).filter (F m), μ m ω) ≤ C₀ * Real.exp (-c₆ * k)) :
    ∑ m ∈ Bands, ν m ≤ (Real.sqrt M₂ * Real.sqrt C₀) * Real.exp (-c * k) * S := by
  have hsum := band_sum_transport_upper Bands Ω_set μ hμ W F ν (fun _ => k) s_band
    hM₂ hC₀ hc (fun _ _ => hk) hs hS htransport hL2 hfair
  have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt (Real.exp_pos (-c * k)))
  have hleft :
      Real.exp (-c * k) * (∑ m ∈ Bands, Real.exp (c * k) * ν m) = ∑ m ∈ Bands, ν m := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : -c * k + c * k = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rw [hleft] at hmul
  linarith

/-!
## Section 3: §§4–6 Geometric Launch Scales, Two-Sweep Budgets, Coalescing Groups, & Lower Bound
-/

/-- Geometric stage length `n_i = ⌊λ * m / (16 * D ^ (i - 1))⌋₊` (`W2048` §4 line 106). -/
noncomputable def scaleLen (lam m : ℝ) (D i : ℕ) : ℕ :=
  ⌊lam * m / (16 * (D : ℝ) ^ (i - 1))⌋₊

theorem scaleLen_cast_le {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 ≤ m) (D i : ℕ) :
    (scaleLen lam m D i : ℝ) ≤ lam * m / (16 * (D : ℝ) ^ (i - 1)) :=
  Nat.floor_le (by positivity)

/-- Exact floor-monotonicity of geometric stage lengths (`1 ≤ j ≤ i`):
`D ^ (i - j) * scaleLen lam m D i ≤ scaleLen lam m D j` without any rounding loss. -/
theorem pow_mul_scaleLen_le_scaleLen
    {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 ≤ m)
    {D j i : ℕ} (hD : 0 < D) (hj : 1 ≤ j) (hji : j ≤ i) :
    D ^ (i - j) * scaleLen lam m D i ≤ scaleLen lam m D j := by
  unfold scaleLen
  apply Nat.le_floor
  push_cast
  have hle :
      ((⌊lam * m / (16 * (D : ℝ) ^ (i - 1))⌋₊ : ℕ) : ℝ) ≤
        lam * m / (16 * (D : ℝ) ^ (i - 1)) :=
    Nat.floor_le (by positivity)
  have hpow : (D : ℝ) ^ (i - 1) = (D : ℝ) ^ (j - 1) * (D : ℝ) ^ (i - j) := by
    rw [← pow_add]
    congr 1
    omega
  have hDpow_pos : (0 : ℝ) < (D : ℝ) ^ (i - j) := by positivity
  have hD_ne : (D : ℝ) ^ (j - 1) ≠ 0 := by positivity
  calc (D : ℝ) ^ (i - j) * ((⌊lam * m / (16 * (D : ℝ) ^ (i - 1))⌋₊ : ℕ) : ℝ)
      ≤ (D : ℝ) ^ (i - j) * (lam * m / (16 * (D : ℝ) ^ (i - 1))) :=
        mul_le_mul_of_nonneg_left hle (le_of_lt hDpow_pos)
    _ = lam * m / (16 * (D : ℝ) ^ (j - 1)) := by
        rw [hpow]
        field_simp [ne_of_gt hDpow_pos, hD_ne]

/-- The outward + inward two-sweep schedule `[0, ..., k - 1] ++ [k - 2, ..., 0]` matching
`sweep = list(range(k)) + list(range(k-2, -1, -1))` in `check_budgets` (`W2048` line 224). -/
def sweepIndices (k : ℕ) : List ℕ :=
  List.range k ++ (List.range (k - 1)).reverse

theorem list_sum_sweepIndices {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ((sweepIndices k).map f).sum =
      (∑ i ∈ Finset.range k, f i) + (∑ i ∈ Finset.range (k - 1), f i) := by
  unfold sweepIndices
  rw [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse]
  rfl

private theorem sum_geom_reflect_lt {D : ℝ} (hD : 1 < D) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range k, D ^ (k - 1 - i) < (D / (D - 1)) * D ^ (k - 1) := by
  have hreflect : ∑ i ∈ Finset.range k, D ^ (k - 1 - i) = ∑ j ∈ Finset.range k, D ^ j :=
    Finset.sum_range_reflect (fun j => D ^ j) k
  rw [hreflect]
  have hD1 : 0 < D - 1 := sub_pos.mpr hD
  have hident : (∑ j ∈ Finset.range k, D ^ j) * (D - 1) = D ^ k - 1 :=
    geom_sum_mul D k
  have hpow : D ^ k = D * D ^ (k - 1) := by
    have hk1 : (k - 1) + 1 = k := by omega
    conv_lhs => rw [← hk1, pow_succ']
  have hlt : (∑ j ∈ Finset.range k, D ^ j) * (D - 1) < D * D ^ (k - 1) := by
    linarith
  calc ∑ j ∈ Finset.range k, D ^ j
      = ((∑ j ∈ Finset.range k, D ^ j) * (D - 1)) / (D - 1) :=
          (mul_div_cancel_right₀ _ (ne_of_gt hD1)).symm
    _ < (D * D ^ (k - 1)) / (D - 1) := div_lt_div_of_pos_right hlt hD1
    _ = (D / (D - 1)) * D ^ (k - 1) := by ring

/-- **Two-sweep geometric duration bound in `ℝ` (`W2048` §6 & `check_budgets` line 225)**:
For all `k ≥ 1` and `D ≥ 2` (hence in particular `D ≥ 256 = 4 ^ 4`),
`∑_{i ∈ sweepIndices k} D ^ (k - 1 - i) < (2 * D / (D - 1)) * D ^ (k - 1) ≤ 4 * D ^ (k - 1)`. -/
theorem two_sweep_geom_sum_lt_real {D k : ℕ} (hD : 2 ≤ D) (hk : 1 ≤ k) :
    (((sweepIndices k).map (fun i => (D : ℝ) ^ (k - 1 - i))).sum <
      (2 * (D : ℝ) / ((D : ℝ) - 1)) * (D : ℝ) ^ (k - 1)) ∧
    ((2 * (D : ℝ) / ((D : ℝ) - 1)) * (D : ℝ) ^ (k - 1) ≤ 4 * (D : ℝ) ^ (k - 1)) := by
  rw [list_sum_sweepIndices]
  have hD_real : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < (D : ℝ) := by linarith
  have h1 := sum_geom_reflect_lt hD1 hk
  have hsub :
      ∑ i ∈ Finset.range (k - 1), (D : ℝ) ^ (k - 1 - i) ≤
        ∑ i ∈ Finset.range k, (D : ℝ) ^ (k - 1 - i) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le k 1)) (fun _ _ _ => by positivity)
  constructor
  · calc (∑ i ∈ Finset.range k, (D : ℝ) ^ (k - 1 - i)) +
          (∑ i ∈ Finset.range (k - 1), (D : ℝ) ^ (k - 1 - i))
        ≤ 2 * ∑ i ∈ Finset.range k, (D : ℝ) ^ (k - 1 - i) := by linarith
      _ < 2 * (((D : ℝ) / ((D : ℝ) - 1)) * (D : ℝ) ^ (k - 1)) := by linarith
      _ = (2 * (D : ℝ) / ((D : ℝ) - 1)) * (D : ℝ) ^ (k - 1) := by ring
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by linarith)]
    linarith

/-- **Exact `ℕ` two-sweep geometric duration bound (`check_budgets` line 225)**:
For all `k ≥ 1` and `D ≥ 2` (and hence all `D ≥ 256`),
`((sweepIndices k).map (fun i => D ^ (k - 1 - i))).sum < 4 * D ^ (k - 1)`. -/
theorem two_sweep_geom_sum_lt_four_pow {D k : ℕ} (hD : 2 ≤ D) (hk : 1 ≤ k) :
    ((sweepIndices k).map (fun i => D ^ (k - 1 - i))).sum < 4 * D ^ (k - 1) := by
  rcases two_sweep_geom_sum_lt_real hD hk with ⟨h1, h2⟩
  have hlt : (((sweepIndices k).map (fun i => (D : ℝ) ^ (k - 1 - i))).sum) <
      4 * (D : ℝ) ^ (k - 1) := lt_of_lt_of_le h1 h2
  have hcast :
      (((sweepIndices k).map (fun i => D ^ (k - 1 - i))).sum : ℝ) =
        ((sweepIndices k).map (fun i => (D : ℝ) ^ (k - 1 - i))).sum := by
    rw [Nat.cast_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun i _ => by simp)
  rw [← hcast] at hlt
  exact_mod_cast hlt

/-- Specialization to `D ≥ 256` (`4 ^ 4`). -/
theorem two_sweep_geom_sum_lt_of_D_ge_256 {D k : ℕ} (hD : 256 ≤ D) (hk : 1 ≤ k) :
    ((sweepIndices k).map (fun i => D ^ (k - 1 - i))).sum < 4 * D ^ (k - 1) :=
  two_sweep_geom_sum_lt_four_pow (by omega) hk

/-- **Total two-sweep step count bound (`W2048` §6 line 162)**:
When `0 < lam`, `0 < m`, `1 ≤ k`, and `2 ≤ D` (in particular `256 ≤ D`), the total number of
steps across all forward and inward stages is strictly less than `lam * m / 4`. -/
theorem two_sweep_scaleLen_sum_lt_quarter
    {lam m : ℝ} {D k : ℕ}
    (hlam : 0 < lam) (hm : 0 < m) (hD : 2 ≤ D) (hk : 1 ≤ k) :
    (((sweepIndices k).map (fun i => scaleLen lam m D (i + 1))).sum : ℝ) < lam * m / 4 := by
  have hcast :
      (((sweepIndices k).map (fun i => scaleLen lam m D (i + 1))).sum : ℝ) =
        ((sweepIndices k).map (fun i => (scaleLen lam m D (i + 1) : ℝ))).sum := by
    rw [Nat.cast_list_sum, List.map_map]
    rfl
  rw [hcast, list_sum_sweepIndices]
  let c : ℝ := lam * m / (16 * (D : ℝ) ^ (k - 1))
  have hc_pos : 0 < c := by positivity
  have hterm : ∀ i < k, (scaleLen lam m D (i + 1) : ℝ) ≤ c * (D : ℝ) ^ (k - 1 - i) := by
    intro i hi
    have h1 := scaleLen_cast_le (le_of_lt hlam) (le_of_lt hm) D (i + 1)
    simp only [Nat.add_sub_cancel] at h1
    have hpow : (D : ℝ) ^ (k - 1) = (D : ℝ) ^ i * (D : ℝ) ^ (k - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
    have hEq : lam * m / (16 * (D : ℝ) ^ i) = c * (D : ℝ) ^ (k - 1 - i) := by
      dsimp [c]
      rw [hpow]
      field_simp [ne_of_gt hD_pos]
    linarith
  have hsum1 :
      ∑ i ∈ Finset.range k, (scaleLen lam m D (i + 1) : ℝ) ≤
        c * ∑ i ∈ Finset.range k, (D : ℝ) ^ (k - 1 - i) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => hterm i (Finset.mem_range.mp hi)
  have hsum2 :
      ∑ i ∈ Finset.range (k - 1), (scaleLen lam m D (i + 1) : ℝ) ≤
        c * ∑ i ∈ Finset.range (k - 1), (D : ℝ) ^ (k - 1 - i) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => hterm i (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.sub_le k 1))
  rcases two_sweep_geom_sum_lt_real hD hk with ⟨hgeom1, hgeom2⟩
  rw [list_sum_sweepIndices] at hgeom1
  have hgeom_lt :
      (∑ i ∈ Finset.range k, (D : ℝ) ^ (k - 1 - i)) +
        (∑ i ∈ Finset.range (k - 1), (D : ℝ) ^ (k - 1 - i)) < 4 * (D : ℝ) ^ (k - 1) :=
    lt_of_lt_of_le hgeom1 hgeom2
  have hDpow_ne : (D : ℝ) ^ (k - 1) ≠ 0 := by positivity
  calc (∑ i ∈ Finset.range k, (scaleLen lam m D (i + 1) : ℝ)) +
        (∑ i ∈ Finset.range (k - 1), (scaleLen lam m D (i + 1) : ℝ))
      ≤ c * ((∑ i ∈ Finset.range k, (D : ℝ) ^ (k - 1 - i)) +
          (∑ i ∈ Finset.range (k - 1), (D : ℝ) ^ (k - 1 - i))) := by linarith
    _ < c * (4 * (D : ℝ) ^ (k - 1)) := mul_lt_mul_of_pos_left hgeom_lt hc_pos
    _ = lam * m / 4 := by
        dsimp [c]
        field_simp [hDpow_ne]
        ring

private theorem sum_filter_sweepIndices_eq {M : Type*} [AddCommMonoid M]
    (k j : ℕ) (f : ℕ → M) :
    (((sweepIndices k).filter (fun i => decide (j < i))).map f).sum =
      ((sweepIndices k).map (fun i => if j < i then f i else 0)).sum := by
  induction sweepIndices k with
  | nil => simp
  | cons hd tl ih =>
    by_cases h : j < hd
    · simp [h, ih]
    · simp [h, ih]

/-- **Older-scale displacement allowance bound in `ℝ` (`W2048` Eq. (5) & `check_budgets` line 228)**:
For every `k ≥ 1`, every scale `j < k`, and every ratio `r ≥ 4` (`r = D ^ (1 / 4) ≥ 4` when
`D ≥ 256`), summing `1 / (32 * r ^ (i - j))` over all outward + inward steps `i ∈ sweepIndices k`
with `j < i` satisfies
`< 1 / (16 * (r - 1)) ≤ 1 / 48 < 1 / 4`. -/
theorem older_scale_allowance_sum_lt_quarter_real
    {k j : ℕ} {r : ℝ} (_hk : 1 ≤ k) (hj : j < k) (hr : 4 ≤ r) :
    ((((sweepIndices k).filter (fun i => decide (j < i))).map
      (fun i => (1 : ℝ) / (32 * r ^ (i - j)))).sum < 1 / (16 * (r - 1))) ∧
    (1 / (16 * (r - 1)) ≤ (1 : ℝ) / 48) ∧
    ((1 : ℝ) / 48 < 1 / 4) := by
  rw [sum_filter_sweepIndices_eq, list_sum_sweepIndices]
  have hr_pos : 0 < r := by linarith
  have hr1_pos : 0 < r - 1 := by linarith
  have hsub :
      (∑ i ∈ Finset.range (k - 1),
        if j < i then (1 : ℝ) / (32 * r ^ (i - j)) else 0) ≤
      (∑ i ∈ Finset.range k,
        if j < i then (1 : ℝ) / (32 * r ^ (i - j)) else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le k 1))
      (fun i _ _ => by split_ifs <;> positivity)
  have hreindex :
      (∑ i ∈ Finset.range k, if j < i then (1 : ℝ) / (32 * r ^ (i - j)) else 0) =
        (1 / 32 : ℝ) * ∑ d ∈ Finset.Icc 1 (k - 1 - j), (1 / r) ^ d := by
    have hsplit : k = (j + 1) + (k - 1 - j) := by omega
    conv_lhs => rw [hsplit, Finset.sum_range_add]
    have hleft_zero :
        ∑ i ∈ Finset.range (j + 1),
          (if j < i then (1 : ℝ) / (32 * r ^ (i - j)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hle : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hnot : ¬ j < i := by omega
      simp [hnot]
    rw [hleft_zero, zero_add]
    let m := k - 1 - j
    have hbij :
        (∑ d ∈ Finset.range m,
          if j < (j + 1) + d then (1 : ℝ) / (32 * r ^ ((j + 1) + d - j)) else 0) =
        (1 / 32 : ℝ) * ∑ d ∈ Finset.Icc 1 m, (1 / r) ^ d := by
      rw [mul_sum]
      refine Finset.sum_bij (fun d _ => d + 1) ?_ ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_range] at hd
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro d₁ _ d₂ _ heq
        omega
      · intro z hz
        rcases Finset.mem_Icc.mp hz with ⟨hz1, hzm⟩
        refine ⟨z - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro d _
        have hlt : j < (j + 1) + d := by omega
        have hsub_eq : (j + 1) + d - j = d + 1 := by omega
        simp only [hlt, ↓reduceIte, hsub_eq, one_div_pow]
        ring
    exact hbij
  let q : ℝ := 1 / r
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := by
    dsimp [q]
    rw [div_lt_one hr_pos]
    linarith
  have hstrict_geom : ∑ d ∈ Finset.Icc 1 (k - 1 - j), q ^ d < 1 / (r - 1) := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
    have hident : (∑ d ∈ Finset.Icc 1 (k - 1 - j), q ^ d) * (1 - q) =
        q * (1 - q ^ (k - 1 - j)) := by
      induction (k - 1 - j) with
      | zero => simp
      | succ n ih =>
        have h1le : 1 ≤ n + 1 := by omega
        rw [Finset.sum_Icc_succ_top h1le, add_mul, ih, pow_succ]
        ring
    have hpow_pos : 0 < q ^ (k - 1 - j + 1) := pow_pos hq_pos _
    have hlt_q : (∑ d ∈ Finset.Icc 1 (k - 1 - j), q ^ d) * (1 - q) < q := by
      have hprod : q * (1 - q ^ (k - 1 - j)) = q - q ^ (k - 1 - j + 1) := by
        rw [pow_succ]; ring
      linarith
    have hquo : q / (1 - q) = 1 / (r - 1) := by
      dsimp [q]
      field_simp [ne_of_gt hr_pos, ne_of_gt hr1_pos]
    rw [← hquo, lt_div_iff₀ h1q]
    exact hlt_q
  refine ⟨?_, ?_, by norm_num⟩
  · calc (∑ i ∈ Finset.range k, if j < i then (1 : ℝ) / (32 * r ^ (i - j)) else 0) +
          (∑ i ∈ Finset.range (k - 1), if j < i then (1 : ℝ) / (32 * r ^ (i - j)) else 0)
        ≤ 2 * (∑ i ∈ Finset.range k, if j < i then (1 : ℝ) / (32 * r ^ (i - j)) else 0) :=
          by linarith
      _ = (1 / 16 : ℝ) * ∑ d ∈ Finset.Icc 1 (k - 1 - j), q ^ d := by
          rw [hreindex]; ring
      _ < (1 / 16 : ℝ) * (1 / (r - 1)) := by linarith
      _ = 1 / (16 * (r - 1)) := one_div_mul_one_div 16 (r - 1)
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- Exact rational (`ℚ`) older-scale displacement allowance bound matching `Fraction(1, 32 * 4**(i-j))`
in `check_budgets` (`W2048` lines 227–228) symbolically for all `k ≥ 1`, `j < k`, and `r ≥ 4`. -/
theorem older_scale_allowance_sum_lt_quarter_rat
    {k j : ℕ} {r : ℚ} (hk : 1 ≤ k) (hj : j < k) (hr : 4 ≤ r) :
    (((sweepIndices k).filter (fun i => decide (j < i))).map
      (fun i => (1 : ℚ) / (32 * r ^ (i - j)))).sum < 1 / 4 := by
  have hr_real : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rcases older_scale_allowance_sum_lt_quarter_real hk hj hr_real with ⟨h1, h2, h3⟩
  have hlt_real :
      ((((sweepIndices k).filter (fun i => decide (j < i))).map
        (fun i => (1 : ℝ) / (32 * (r : ℝ) ^ (i - j)))).sum) < (1 / 4 : ℝ) :=
    lt_trans (lt_of_lt_of_le h1 h2) h3
  have hcast :
      (((((sweepIndices k).filter (fun i => decide (j < i))).map
        (fun i => (1 : ℚ) / (32 * r ^ (i - j)))).sum : ℚ) : ℝ) =
      (((sweepIndices k).filter (fun i => decide (j < i))).map
        (fun i => (1 : ℝ) / (32 * (r : ℝ) ^ (i - j)))).sum := by
    rw [Rat.cast_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun i _ => by simp)
  have hcast_q : ((1 / 4 : ℚ) : ℝ) = (1 / 4 : ℝ) := by norm_num
  rw [← hcast, ← hcast_q] at hlt_real
  exact_mod_cast hlt_real

/-- Starting with signed magnitude `x₀ ∈ [a * √n, b * √n]` (`0 < a ≤ b`) and moving by total
displacement `|δ| ≤ a * √n / 4` keeps `x₀ + δ ∈ [a * √n / 2, 2 * b * √n]` (`W2048` §4 line 129). -/
theorem older_scale_displacement_preserved
    {a b sqn x₀ δ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hsqn : 0 ≤ sqn)
    (hx_lo : a * sqn ≤ x₀) (hx_hi : x₀ ≤ b * sqn)
    (hδ : |δ| ≤ a * sqn / 4) :
    a * sqn / 2 ≤ x₀ + δ ∧ x₀ + δ ≤ 2 * b * sqn := by
  have hδ_bounds := abs_le.mp hδ
  have han : 0 ≤ a * sqn := mul_nonneg (le_of_lt ha) hsqn
  have hbn : a * sqn ≤ b * sqn := mul_le_mul_of_nonneg_right hab hsqn
  constructor <;> linarith

/-- **Scale-interval disjointness on each side (`W2048` §4 line 129)**:
Whenever `0 < a`, `0 < b`, `4 * b < a * √D`, and `1 ≤ j < i` with `0 < scaleLen lam m D i`,
the displacement ranges `[a * √n_i / 2, 2 * b * √n_i]` and `[a * √n_j / 2, 2 * b * √n_j]`
satisfy `2 * b * √n_i < a * √n_j / 2` and are strictly disjoint! -/
theorem scaleLen_intervals_disjoint
    {lam m a b : ℝ} {D j i : ℕ}
    (hlam : 0 ≤ lam) (hm : 0 ≤ m) (hD : 1 ≤ D)
    (_ha : 0 < a) (_hb : 0 < b)
    (hratio : 4 * b < a * Real.sqrt (D : ℝ))
    (hj : 1 ≤ j) (hji : j < i)
    (hni_pos : 0 < scaleLen lam m D i) :
    2 * b * Real.sqrt (scaleLen lam m D i : ℝ) <
      a * Real.sqrt (scaleLen lam m D j : ℝ) / 2 ∧
    Disjoint
      (Set.Icc (a * Real.sqrt (scaleLen lam m D i : ℝ) / 2)
        (2 * b * Real.sqrt (scaleLen lam m D i : ℝ)))
      (Set.Icc (a * Real.sqrt (scaleLen lam m D j : ℝ) / 2)
        (2 * b * Real.sqrt (scaleLen lam m D j : ℝ))) := by
  have hD_pow : D ≤ D ^ (i - j) := by
    have hexp : 1 ≤ i - j := by omega
    simpa using Nat.pow_le_pow_right hD hexp
  have hlen : D * scaleLen lam m D i ≤ scaleLen lam m D j :=
    le_trans (Nat.mul_le_mul_right _ hD_pow)
      (pow_mul_scaleLen_le_scaleLen hlam hm hD hj (le_of_lt hji))
  have hlen_real : (D : ℝ) * (scaleLen lam m D i : ℝ) ≤ (scaleLen lam m D j : ℝ) := by
    exact_mod_cast hlen
  have hsq_ni_pos : 0 < Real.sqrt (scaleLen lam m D i : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hni_pos)
  have hsqrt_le :
      Real.sqrt (D : ℝ) * Real.sqrt (scaleLen lam m D i : ℝ) ≤
        Real.sqrt (scaleLen lam m D j : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hlen_real
  have hstrict :
      2 * b * Real.sqrt (scaleLen lam m D i : ℝ) <
        a * Real.sqrt (scaleLen lam m D j : ℝ) / 2 := by
    have h1 : 4 * b * Real.sqrt (scaleLen lam m D i : ℝ) <
        a * (Real.sqrt (D : ℝ) * Real.sqrt (scaleLen lam m D i : ℝ)) := by
      calc 4 * b * Real.sqrt (scaleLen lam m D i : ℝ)
          < (a * Real.sqrt (D : ℝ)) * Real.sqrt (scaleLen lam m D i : ℝ) :=
            mul_lt_mul_of_pos_right hratio hsq_ni_pos
        _ = a * (Real.sqrt (D : ℝ) * Real.sqrt (scaleLen lam m D i : ℝ)) := by ring
    have h2 : a * (Real.sqrt (D : ℝ) * Real.sqrt (scaleLen lam m D i : ℝ)) ≤
        a * Real.sqrt (scaleLen lam m D j : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by linarith [Real.sqrt_nonneg (D : ℝ)])
    linarith
  refine ⟨hstrict, Set.disjoint_left.mpr ?_⟩
  intro x hx1 hx2
  rcases hx1 with ⟨_, hx1_hi⟩
  rcases hx2 with ⟨hx2_lo, _⟩
  linarith

/-- Side sign (`-1` lower side vs `+1` upper side) for bilateral rival classes. -/
inductive SideSign : Type
  | neg : SideSign
  | pos : SideSign
  deriving DecidableEq, Repr

/-- Initial side-separated class table `{(i, sign): {(i, sign)}}` for `i < k` (`check_budgets`
line 231). -/
def initGroups (k : ℕ) : ℕ × SideSign → Option (Finset (ℕ × SideSign)) :=
  fun ⟨i, s⟩ => if i < k then some {(i, s)} else none

/-- One inward-to-outward side-separated merger step at scale `i` (`check_budgets` lines 233–234):
`groups[i, sign].update(groups.pop((i + 1, sign)))` for `sign ∈ {neg, pos}`. -/
def coalesceStep (tbl : ℕ × SideSign → Option (Finset (ℕ × SideSign))) (i : ℕ) :
    ℕ × SideSign → Option (Finset (ℕ × SideSign)) :=
  fun ⟨j, s⟩ =>
    if j = i then
      some ((tbl (i, s)).getD ∅ ∪ (tbl (i + 1, s)).getD ∅)
    else if j = i + 1 then
      none
    else
      tbl (j, s)

/-- Full inward-to-outward coalescing pass folding `i = k - 2, ..., 0` (`check_budgets`
lines 231–235). -/
def coalesceGroups (k : ℕ) : ℕ × SideSign → Option (Finset (ℕ × SideSign)) :=
  (List.range (k - 1)).reverse.foldl coalesceStep (initGroups k)

private def coalesceInvariant (m k : ℕ)
    (tbl : ℕ × SideSign → Option (Finset (ℕ × SideSign))) : Prop :=
  (∀ j < m, ∀ s : SideSign, tbl (j, s) = some {(j, s)}) ∧
  (∀ s : SideSign, tbl (m, s) = some ((Finset.Ico m k).image (fun idx => (idx, s)))) ∧
  (∀ j, m < j → ∀ s : SideSign, tbl (j, s) = none)

private theorem coalesceInvariant_fold (m k : ℕ) (hmk : m < k)
    (tbl : ℕ × SideSign → Option (Finset (ℕ × SideSign)))
    (hinv : coalesceInvariant m k tbl) :
    coalesceInvariant 0 k ((List.range m).reverse.foldl coalesceStep tbl) := by
  induction m generalizing tbl with
  | zero => simpa using hinv
  | succ m ih =>
    have hrev : (List.range (m + 1)).reverse = m :: (List.range m).reverse := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [hrev, List.foldl_cons]
    apply ih (Nat.lt_of_succ_lt hmk)
    rcases hinv with ⟨hlow, hmid, hhigh⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hj s
      have hne1 : j ≠ m := by omega
      have hne2 : j ≠ m + 1 := by omega
      simp only [coalesceStep, hne1, hne2, ↓reduceIte]
      exact hlow j (Nat.lt_succ_of_lt hj) s
    · intro s
      simp only [coalesceStep, ↓reduceIte, hlow m (Nat.lt_succ_self m) s, hmid s, Option.getD_some]
      congr 1
      ext ⟨idx, s'⟩
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico,
        Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨a, ⟨ha1, ha2⟩, rfl, rfl⟩)
        · exact ⟨idx, ⟨le_refl idx, Nat.lt_of_succ_lt hmk⟩, rfl, rfl⟩
        · exact ⟨a, ⟨by omega, ha2⟩, rfl, rfl⟩
      · rintro ⟨a, ⟨ha1, ha2⟩, rfl, rfl⟩
        by_cases ham : a = m
        · subst ham; left; exact ⟨rfl, rfl⟩
        · right; exact ⟨a, ⟨by omega, ha2⟩, rfl, rfl⟩
    · intro j hj s
      by_cases hjm1 : j = m + 1
      · subst hjm1
        simp [coalesceStep]
      · have hne1 : j ≠ m := by omega
        simp only [coalesceStep, hne1, hjm1, ↓reduceIte]
        exact hhigh j (by omega) s

/-- **Symbolic inward-to-outward coalescing absorption theorem (`W2048` §§5–6 & `check_budgets`
lines 231–236)**:
For EVERY `k ≥ 1` and both signs `s ∈ {neg, pos}`,
1. `coalesceGroups k (0, s) = some {(j, s) : j < k}` (all `k` arms on each side coalesce into one
   terminal class on that side), and
2. `coalesceGroups k (j, s) = none` for every `j ≥ 1`. -/
theorem coalesceGroups_terminal {k : ℕ} (hk : 1 ≤ k) :
    (∀ s : SideSign,
      coalesceGroups k (0, s) = some ((Finset.range k).image (fun j => (j, s)))) ∧
    (∀ j, 1 ≤ j → ∀ s : SideSign, coalesceGroups k (j, s) = none) := by
  have hinit : coalesceInvariant (k - 1) k (initGroups k) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j hj s
      unfold initGroups
      have hjk : j < k := by omega
      simp [hjk]
    · intro s
      unfold initGroups
      have hk1 : k - 1 < k := by omega
      simp only [hk1, ↓reduceIte]
      congr 1
      ext ⟨idx, s'⟩
      simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨k - 1, ⟨le_refl _, hk1⟩, rfl, rfl⟩
      · rintro ⟨a, ⟨ha1, ha2⟩, rfl, rfl⟩
        have ham : a = k - 1 := by omega
        exact ⟨ham, rfl⟩
    · intro j hj s
      unfold initGroups
      have hnot : ¬ j < k := by omega
      simp [hnot]
  have hfinal := coalesceInvariant_fold (k - 1) k (by omega) (initGroups k) hinit
  rcases hfinal with ⟨_, h0, hgt⟩
  unfold coalesceGroups
  constructor
  · intro s
    rw [h0 s, Nat.Ico_zero_eq_range]
  · intro j hj s
    exact hgt j (by omega) s

/-- The coalesced lower and upper classes are completely disjoint (`neg ≠ pos`). -/
theorem coalesceGroups_sides_disjoint (k : ℕ) :
    Disjoint
      ((Finset.range k).image (fun j => (j, SideSign.neg)))
      ((Finset.range k).image (fun j => (j, SideSign.pos))) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨j₂, _, hEq⟩
  cases hEq

/-- The active rival keys remaining in `(Finset.range k) ×ˢ {neg, pos}` after `coalesceGroups k`
are exclusively `{(0, neg), (0, pos)}` (cardinality `2`), so together with `main` there are
**always exactly `3` terminal classes** regardless of `k` (`W2048` §1 line 36 & §6 line 175)! -/
def activeRivalKeys (k : ℕ) : Finset (ℕ × SideSign) :=
  ((Finset.range k) ×ˢ ({SideSign.neg, SideSign.pos} : Finset SideSign)).filter
    (fun key => (coalesceGroups k key).isSome)

theorem activeRivalKeys_eq_two_and_terminal_three {k : ℕ} (hk : 1 ≤ k) :
    activeRivalKeys k = {(0, SideSign.neg), (0, SideSign.pos)} ∧
    (activeRivalKeys k).card + 1 = 3 := by
  rcases coalesceGroups_terminal hk with ⟨h0, hgt⟩
  have hset : activeRivalKeys k = {(0, SideSign.neg), (0, SideSign.pos)} := by
    ext ⟨j, s⟩
    simp only [activeRivalKeys, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases j with _ | j
    · have hk_pos : 0 < k := by omega
      rcases s with _ | _ <;> simp [h0, hk_pos]
    · have hnone := hgt (j + 1) (Nat.succ_pos j) s
      simp [hnone]
  refine ⟨hset, ?_⟩
  rw [hset]
  decide

/-- **Inductive two-sweep cut probability lower bound (`W2048` §5 Eq. (8))**:
If the forward stage passes with probability `P 0 ≥ (p / 2) ^ k`, and each of the `k - 1` inward
mergers satisfies `P (t + 1) ≥ p' * (P t - err t)` (`0 ≤ p' ≤ 1`, `0 ≤ err t`, charging bad-offset
losses in the original word law without conditioning on future cuts), then
`P (k - 1) ≥ (p / 2) ^ k * (p') ^ (k - 1) - ∑_{t < k - 1} err t`. -/
theorem inductive_cut_lower_bound
    (P err : ℕ → ℝ) {p p' : ℝ} {k : ℕ}
    (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (herr : ∀ t < k - 1, 0 ≤ err t)
    (hP0 : (p / 2) ^ k ≤ P 0)
    (hstep : ∀ t < k - 1, p' * (P t - err t) ≤ P (t + 1)) :
    (p / 2) ^ k * (p') ^ (k - 1) - ∑ t ∈ Finset.range (k - 1), err t ≤ P (k - 1) := by
  have hgen : ∀ r ≤ k - 1,
      (p / 2) ^ k * (p') ^ r - ∑ t ∈ Finset.range r, err t ≤ P r := by
    intro r
    induction r with
    | zero =>
      intro _
      simpa using hP0
    | succ r ih =>
      intro hr
      have hr_lt : r < k - 1 := Nat.lt_of_succ_le hr
      have hprev := ih (le_of_lt hr_lt)
      have herr_r := herr r hr_lt
      have hstep_r := hstep r hr_lt
      rw [Finset.sum_range_succ, pow_succ]
      have hmul : p' * ((p / 2) ^ k * (p') ^ r - ∑ t ∈ Finset.range r, err t) ≤ p' * P r :=
        mul_le_mul_of_nonneg_left hprev hp'0
      have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.range r, err t :=
        sum_nonneg fun t ht => herr t (lt_trans (Finset.mem_range.mp ht) hr_lt)
      have hloss1 : p' * (∑ t ∈ Finset.range r, err t) ≤ ∑ t ∈ Finset.range r, err t := by
        nlinarith
      have hloss2 : p' * err r ≤ err r := by nlinarith
      linarith
  exact hgen (k - 1) (le_refl _)

/-- **Exponential prefix-pass lower bound & `m ^ (-3)` domination (`W2048` §6 lines 162–165)**:
When `0 < p`, `0 < p' ≤ 1`, `0 < p''`, `C₁₁ = -log((p / 2) * p') ≥ 0` (i.e. `(p / 2) * p' ≤ 1`),
`C₁₁ * κ ≤ 1`, `1 ≤ k ≤ κ * log m`, `1 ≤ m`, and `2 * C_err ≤ p'' * m ^ 2`, we have
`((p / 2) ^ k * (p') ^ (k - 1) - C_err / m ^ 3) * p'' ≥ (p'' / 2) * exp(-C₁₁ * k)`
(and also `(p / 2) ^ k * (p') ^ (k - 1) * p'' - C_err / m ^ 3 ≥ (p'' / 2) * exp(-C₁₁ * k)` when
`p'' ≤ 1`). -/
theorem prefix_pass_exp_lower_bound
    {p p' p'' C_err κ m : ℝ} {k : ℕ}
    (hp : 0 < p) (hp'0 : 0 < p') (hp'1 : p' ≤ 1)
    (hp_prod_le : (p / 2) * p' ≤ 1)
    (hp'' : 0 < p'')
    (hC_err : 0 ≤ C_err)
    (hκ : -Real.log ((p / 2) * p') * κ ≤ 1)
    (hk1 : 1 ≤ k) (hkm : (k : ℝ) ≤ κ * Real.log m)
    (hm1 : 1 ≤ m)
    (hm_large : 2 * C_err ≤ p'' * m ^ 2) :
    let C₁₁ := -Real.log ((p / 2) * p')
    0 ≤ C₁₁ ∧
    (p'' / 2) * Real.exp (-C₁₁ * (k : ℝ)) ≤
      (p / 2) ^ k * (p') ^ (k - 1) * p'' - C_err / m ^ 3 := by
  intro C₁₁
  have hprod_pos : 0 < (p / 2) * p' := by positivity
  have hC₁₁_nonneg : 0 ≤ C₁₁ := by
    dsimp [C₁₁]
    linarith [Real.log_nonpos (le_of_lt hprod_pos) hp_prod_le]
  refine ⟨hC₁₁_nonneg, ?_⟩
  have hp'_pow : (p') ^ k ≤ (p') ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ]
    have hpos : 0 ≤ (p') ^ (k - 1) := by positivity
    nlinarith
  have hmain_term : p'' * Real.exp (-C₁₁ * (k : ℝ)) ≤ (p / 2) ^ k * (p') ^ (k - 1) * p'' := by
    have hexp_eq : Real.exp (-C₁₁ * (k : ℝ)) = ((p / 2) * p') ^ k := by
      dsimp [C₁₁]
      have h1 : - -Real.log ((p / 2) * p') * (k : ℝ) = (k : ℝ) * Real.log ((p / 2) * p') := by ring
      rw [h1, Real.exp_nat_mul, Real.exp_log hprod_pos]
    rw [hexp_eq, mul_pow]
    have hle : (p / 2) ^ k * (p') ^ k ≤ (p / 2) ^ k * (p') ^ (k - 1) :=
      mul_le_mul_of_nonneg_left hp'_pow (by positivity)
    nlinarith
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hlogm_nonneg : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hCk_le_logm : C₁₁ * (k : ℝ) ≤ Real.log m := by
    calc C₁₁ * (k : ℝ)
        ≤ C₁₁ * (κ * Real.log m) := mul_le_mul_of_nonneg_left hkm hC₁₁_nonneg
      _ = (C₁₁ * κ) * Real.log m := by ring
      _ ≤ 1 * Real.log m := mul_le_mul_of_nonneg_right hκ hlogm_nonneg
      _ = Real.log m := one_mul _
  have hinv_m : 1 / m ≤ Real.exp (-C₁₁ * (k : ℝ)) := by
    have hm_exp : 1 / m = Real.exp (-Real.log m) := by
      rw [Real.exp_neg, Real.exp_log hm_pos, one_div]
    rw [hm_exp]
    apply Real.exp_le_exp.mpr
    linarith
  have herr_le : C_err / m ^ 3 ≤ (p'' / 2) * Real.exp (-C₁₁ * (k : ℝ)) := by
    have hdiv1 : C_err / m ^ 2 ≤ p'' / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc C_err / m ^ 3
        = (C_err / m ^ 2) * (1 / m) := by ring
      _ ≤ (p'' / 2) * (1 / m) := mul_le_mul_of_nonneg_right hdiv1 (by positivity)
      _ ≤ (p'' / 2) * Real.exp (-C₁₁ * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_m (by positivity)
  have _ := hC_err
  linarith

/-- **Band-sum lower bound (`W2048` §6 Eq. (9) → Eq. (1) lower)**:
If on every band `m`, `ν_m ≥ c_lift * (lam_m * b_m) * exp(-C₁₁ * k_m)` (`Eq. (9)`) and
`∑_m lam_m * b_m ≥ c_S * S` (`W1997 (1)`), then for every `C ≥ C₁₁`,
`∑_m exp(C * k_m) * ν_m ≥ (c_lift * c_S) * S`. -/
theorem band_sum_lower_bound {ι : Type*}
    (Bands : Finset ι)
    (ν lam_b k_band : ι → ℝ)
    {c_lift c_S C₁₁ C S : ℝ}
    (hc_lift : 0 ≤ c_lift) (hC : C₁₁ ≤ C)
    (hlam_b : ∀ m ∈ Bands, 0 ≤ lam_b m)
    (hk : ∀ m ∈ Bands, 0 ≤ k_band m)
    (hS : c_S * S ≤ ∑ m ∈ Bands, lam_b m)
    (hlift : ∀ m ∈ Bands, c_lift * lam_b m * Real.exp (-C₁₁ * k_band m) ≤ ν m) :
    (c_lift * c_S) * S ≤ ∑ m ∈ Bands, Real.exp (C * k_band m) * ν m := by
  have hper_band : ∀ m ∈ Bands, c_lift * lam_b m ≤ Real.exp (C * k_band m) * ν m := by
    intro m hm
    have hexp_ge1 : 1 ≤ Real.exp (C * k_band m) * Real.exp (-C₁₁ * k_band m) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hkm := hk m hm
      nlinarith
    calc c_lift * lam_b m
        = (c_lift * lam_b m) * 1 := (mul_one _).symm
      _ ≤ (c_lift * lam_b m) * (Real.exp (C * k_band m) * Real.exp (-C₁₁ * k_band m)) :=
          mul_le_mul_of_nonneg_left hexp_ge1 (mul_nonneg hc_lift (hlam_b m hm))
      _ = Real.exp (C * k_band m) * (c_lift * lam_b m * Real.exp (-C₁₁ * k_band m)) := by ring
      _ ≤ Real.exp (C * k_band m) * ν m :=
          mul_le_mul_of_nonneg_left (hlift m hm) (le_of_lt (Real.exp_pos _))
  calc (c_lift * c_S) * S
      = c_lift * (c_S * S) := by ring
    _ ≤ c_lift * ∑ m ∈ Bands, lam_b m := mul_le_mul_of_nonneg_left hS hc_lift
    _ = ∑ m ∈ Bands, c_lift * lam_b m := mul_sum _ _ _
    _ ≤ ∑ m ∈ Bands, Real.exp (C * k_band m) * ν m := sum_le_sum fun m hm => hper_band m hm

/-- Uniform-`k` specialization of the band-sum lower bound (`W2048` Eq. (2) lower):
`∑_m ν_m(E_m(k)) ≥ (c_lift * c_S) * exp(-C₁₁ * k) * S`. -/
theorem band_sum_lower_bound_uniform {ι : Type*}
    (Bands : Finset ι)
    (ν lam_b : ι → ℝ)
    {c_lift c_S C₁₁ k S : ℝ}
    (hc_lift : 0 ≤ c_lift) (hk : 0 ≤ k)
    (hlam_b : ∀ m ∈ Bands, 0 ≤ lam_b m)
    (hS : c_S * S ≤ ∑ m ∈ Bands, lam_b m)
    (hlift : ∀ m ∈ Bands, c_lift * lam_b m * Real.exp (-C₁₁ * k) ≤ ν m) :
    (c_lift * c_S) * Real.exp (-C₁₁ * k) * S ≤ ∑ m ∈ Bands, ν m := by
  have hsum := band_sum_lower_bound Bands ν lam_b (fun _ => k)
    hc_lift (le_refl C₁₁) hlam_b (fun _ _ => hk) hS hlift
  have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt (Real.exp_pos (-C₁₁ * k)))
  have hright :
      Real.exp (-C₁₁ * k) * (∑ m ∈ Bands, Real.exp (C₁₁ * k) * ν m) = ∑ m ∈ Bands, ν m := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : -C₁₁ * k + C₁₁ * k = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rw [hright] at hmul
  linarith

/-- **Unified Two-Sided Bilateral Rival Mass Theorem (`W2048` Eqs. (1) & (2) combined)**:
Simultaneously establishes both the band-sum upper bound `∑_m e^{c k_m} ν_m ≤ C_up * S` and the
band-sum lower bound `∑_m e^{C k_m} ν_m ≥ c_lo * S` of `W2048` Eq. (1). -/
theorem bilateral_rival_two_sided_bounds {ι Ω : Type*}
    (Bands : Finset ι)
    (Ω_set : ι → Finset Ω) (μ : ι → Ω → ℝ) (hμ : ∀ m ∈ Bands, ∀ ω ∈ Ω_set m, 0 ≤ μ m ω)
    (W : ι → Ω → ℝ)
    (F : ι → Ω → Prop) [∀ m, DecidablePred (F m)]
    (ν k_band s_band lam_b : ι → ℝ)
    {M₂ C₀ c₆ c C₁₁ C c_lift c_S S : ℝ}
    (hM₂ : 0 ≤ M₂) (hC₀ : 0 ≤ C₀) (hc : c ≤ c₆ / 2)
    (hc_lift : 0 ≤ c_lift) (hC : C₁₁ ≤ C)
    (hk : ∀ m ∈ Bands, 0 ≤ k_band m)
    (hs : ∀ m ∈ Bands, 0 ≤ s_band m)
    (hlam_b : ∀ m ∈ Bands, 0 ≤ lam_b m)
    (hS_up : ∑ m ∈ Bands, s_band m ≤ S)
    (hS_lo : c_S * S ≤ ∑ m ∈ Bands, lam_b m)
    (htransport : ∀ m ∈ Bands,
      ν m ≤ ∑ ω ∈ Ω_set m, μ m ω * (W m ω * (if F m ω then (1 : ℝ) else 0)))
    (hL2 : ∀ m ∈ Bands, ∑ ω ∈ Ω_set m, μ m ω * (W m ω) ^ 2 ≤ M₂ * (s_band m) ^ 2)
    (hfair : ∀ m ∈ Bands,
      (∑ ω ∈ (Ω_set m).filter (F m), μ m ω) ≤ C₀ * Real.exp (-c₆ * k_band m))
    (hlift : ∀ m ∈ Bands, c_lift * lam_b m * Real.exp (-C₁₁ * k_band m) ≤ ν m) :
    (∑ m ∈ Bands, Real.exp (c * k_band m) * ν m ≤ (Real.sqrt M₂ * Real.sqrt C₀) * S) ∧
    ((c_lift * c_S) * S ≤ ∑ m ∈ Bands, Real.exp (C * k_band m) * ν m) :=
  ⟨band_sum_transport_upper Bands Ω_set μ hμ W F ν k_band s_band
      hM₂ hC₀ hc hk hs hS_up htransport hL2 hfair,
   band_sum_lower_bound Bands ν lam_b k_band hc_lift hC hlam_b hk hS_lo hlift⟩

/-!
## Section 4: §7 Conditional Rival-Class Census Shift-Invariance & `decide +kernel` Certificates
-/

/-- Unit-bit XOR on an even natural number: `(2 * k) ^^^ 1 = 2 * k + 1`. -/
theorem xor_one_even (k : ℕ) : (2 * k) ^^^ 1 = 2 * k + 1 := by
  change Nat.xor (2 * k) 1 = 2 * k + 1
  unfold Nat.xor Nat.bitwise
  by_cases hk : k = 0
  · subst hk; decide
  · simp [Nat.bitwise, hk, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) / 2 = 0 by decide]
    omega

/-- Unit-bit XOR on an odd natural number: `(2 * k + 1) ^^^ 1 = 2 * k`. -/
theorem xor_one_odd (k : ℕ) : (2 * k + 1) ^^^ 1 = 2 * k := by
  rcases k with _ | k
  · decide
  · change Nat.xor (2 * (k + 1) + 1) 1 = 2 * (k + 1)
    unfold Nat.xor Nat.bitwise
    simp [Nat.bitwise, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) / 2 = 0 by decide,
      show (2 * (k + 1) + 1) % 2 = 1 by omega]
    omega

/-- Unit-bit XOR commutes with adding any even multiple `2 * Q`:
`(y + 2 * Q) ^^^ 1 = (y ^^^ 1) + 2 * Q`. -/
theorem add_two_mul_xor_one (y Q : ℕ) : (y + 2 * Q) ^^^ 1 = (y ^^^ 1) + 2 * Q := by
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · rcases (⟨y / 2, by omega⟩ : ∃ k, y = 2 * k) with ⟨k, rfl⟩
    have hsum : 2 * k + 2 * Q = 2 * (k + Q) := by ring
    rw [hsum, xor_one_even, xor_one_even]
    ring
  · rcases (⟨y / 2, by omega⟩ : ∃ k, y = 2 * k + 1) with ⟨k, rfl⟩
    have hsum : 2 * k + 1 + 2 * Q = 2 * (k + Q) + 1 := by ring
    rw [hsum, xor_one_odd, xor_one_odd]
    ring

/-- Single shortcut step with optional unit-bit toggle (`W2048` lines 239–247):
toggles bit `0` of `x` if `toggle = true`, records the resulting parity `x' % 2`, and steps via
`Collatz.T₁ x'`. -/
def rivalStep (x : ℕ) (toggle : Bool) : ℕ × ℕ :=
  let x' := if toggle then x ^^^ 1 else x
  (T₁ x', x' % 2)

/-- Unit-bit toggle rival trajectory `rivalState x n s` over `n` shortcut steps (`W2048` §7
`state(x, n, s)` lines 242–248), where `s = none` represents the untoggled main orbit (`s = -1` in
Python) and `s = some t₀` toggles bit `0` at step `t = t₀`. Returns `(terminalState, oddCount)`. -/
def rivalState (x : ℕ) : ℕ → Option ℕ → ℕ × ℕ
  | 0, _ => (x, 0)
  | n + 1, s =>
      let p := rivalState x n s
      let q := rivalStep p.1 (decide (s = some n))
      (q.1, p.2 + q.2)

/-- Set of distinct rival `(state, oddCount)` pairs at time `2 * b` over launches `s ∈ {-1} ∪ [0, b)`
(`{state(x, 2*b, s) for s in range(-1, b)}` in `W2048` line 251). -/
def rivalCensusSet (x b : ℕ) : Finset (ℕ × ℕ) :=
  (insert (none : Option ℕ) ((Finset.range b).image some)).image (fun s => rivalState x (2 * b) s)

/-- Number of distinct affine forms at time `2 * b` (`count(x, b)` in `W2048` line 250). -/
def rivalCensusCount (x b : ℕ) : ℕ :=
  (rivalCensusSet x b).card

/-- High-start lower bound: if `2 ^ L * M ≤ x`, then at every step `t ≤ L` and for every toggle
schedule `s`, `2 ^ (L - t) * M ≤ (rivalState x t s).1`. In particular, when `M ≥ 1`, no iterate
ever hits `0` through `L` steps! -/
theorem two_pow_mul_le_rivalState {x L M : ℕ} (hx : 2 ^ L * M ≤ x) (s : Option ℕ) :
    ∀ t ≤ L, 2 ^ (L - t) * M ≤ (rivalState x t s).1 := by
  intro t
  induction t with
  | zero =>
    intro _
    simpa [rivalState] using hx
  | succ t ih =>
    intro ht
    have hprev := ih (le_of_lt ht)
    have hpow : 2 ^ (L - t) * M = 2 * (2 ^ (L - (t + 1)) * M) := by
      have hsub : L - t = (L - (t + 1)) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    rw [hpow] at hprev
    let y := (rivalState x t s).1
    change 2 ^ (L - (t + 1)) * M ≤ (rivalStep y (decide (s = some t))).1
    unfold rivalStep
    dsimp only
    let y' := if decide (s = some t) then y ^^^ 1 else y
    have hy' : 2 * (2 ^ (L - (t + 1)) * M) ≤ y' := by
      dsimp [y']
      split_ifs
      · rcases Nat.mod_two_eq_zero_or_one y with hy | hy
        · have hk : 2 * (y / 2) = y := by omega
          rw [← hk, xor_one_even]
          omega
        · have hk : 2 * (y / 2) + 1 = y := by omega
          rw [← hk, xor_one_odd]
          omega
      · exact hprev
    rcases Nat.mod_two_eq_zero_or_one y' with hpar | hpar
    · rw [T₁_even hpar]
      omega
    · rw [T₁_odd hpar]
      omega

/-- Corollary for high starts `x = 2 ^ (shift + 2 * b) * M + v * 2 ^ shift + r` with `1 ≤ M`:
every iterate `(rivalState x t s).1` for `t ≤ shift + 2 * b` is strictly positive (`> 0`). -/
theorem rivalState_high_start_pos
    {b shift M v r t : ℕ} (hM : 1 ≤ M) (ht : t ≤ shift + 2 * b) (s : Option ℕ) :
    0 < (rivalState (2 ^ (shift + 2 * b) * M + v * 2 ^ shift + r) t s).1 := by
  have hx : 2 ^ (shift + 2 * b) * M ≤ 2 ^ (shift + 2 * b) * M + v * 2 ^ shift + r := by omega
  have hle := two_pow_mul_le_rivalState hx s t ht
  have hpos : 0 < 2 ^ (shift + 2 * b - t) * M :=
    Nat.mul_pos (pow_pos (by decide) _) (lt_of_lt_of_le Nat.zero_lt_one hM)
  exact lt_of_lt_of_le hpos hle

/-- Untoggled `rivalState x n none` coincides with `(T₁^[n] x, oddCount x n)`. -/
theorem rivalState_none (x n : ℕ) :
    rivalState x n none = (T₁^[n] x, oddCount x n) := by
  induction n with
  | zero => simp [rivalState]
  | succ n ih =>
    have hfalse : decide ((none : Option ℕ) = some n) = false := rfl
    simp only [rivalState, ih, hfalse, rivalStep, Bool.false_eq_true, ↓reduceIte]
    rw [Function.iterate_succ_apply' T₁ n x, oddCount_succ]

/-- If the toggle time `t₀` is at or after the horizon `n` (`n ≤ t₀`), `rivalState x n (some t₀)`
agrees identically with the untoggled prefix `rivalState x n none`. -/
theorem rivalState_some_of_le (x : ℕ) {n t₀ : ℕ} (h : n ≤ t₀) :
    rivalState x n (some t₀) = rivalState x n none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (le_of_lt h)
    have hne : (some t₀ = some n) ↔ False := by
      simp
      omega
    simp [rivalState, hprev, hne]

/-- Exact concatenation identity for the untoggled main trajectory across `shift + m` steps. -/
theorem rivalState_add_none (x shift m : ℕ) :
    rivalState x (shift + m) none =
      let p := rivalState x shift none
      let q := rivalState p.1 m none
      (q.1, p.2 + q.2) := by
  induction m with
  | zero =>
    simp [rivalState]
  | succ m ih =>
    rw [← Nat.add_assoc]
    have hf1 : decide ((none : Option ℕ) = some (shift + m)) = false := rfl
    have hf2 : decide ((none : Option ℕ) = some m) = false := rfl
    simp only [rivalState, ih, hf1, hf2]
    ring_nf

/-- **Shift-concatenation identity for toggled rival trajectories (`W2048` §7 `check_census`
lines 262–265)**:
For any `x, shift, m, u : ℕ`, toggling at step `shift + u` over horizon `shift + m` equals running
`shift` untoggled steps to `(y, h) = rivalState x shift none` and then running `m` steps from `y`
toggling at step `u`, adding `h` to the accumulated odd count! -/
theorem rivalState_add_some (x shift m u : ℕ) :
    rivalState x (shift + m) (some (shift + u)) =
      let p := rivalState x shift none
      let q := rivalState p.1 m (some u)
      (q.1, p.2 + q.2) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero]
    rw [rivalState_some_of_le x (Nat.le_add_right shift u)]
    simp [rivalState]
  | succ m ih =>
    rw [← Nat.add_assoc]
    have hdec : decide (some (shift + u) = some (shift + m)) = decide (some u = some m) := by
      by_cases h : u = m <;> simp [h]
    simp only [rivalState, ih, hdec]
    ring_nf

/-- Shifted toggle schedule set `{none} ∪ {some (shift + u) : u < b}` matching
`[-1] + list(range(shift, shift + b))` in `check_census` (`W2048` lines 264–265). -/
def shiftedToggleSet (b shift : ℕ) : Finset (Option ℕ) :=
  insert (none : Option ℕ) ((Finset.range b).image (fun u => some (shift + u)))

/-- Distinct rival `(state, oddCount)` pairs at `shift + 2 * b` over `shiftedToggleSet b shift`. -/
def shiftedRivalStates (x b shift : ℕ) : Finset (ℕ × ℕ) :=
  (shiftedToggleSet b shift).image (fun s => rivalState x (shift + 2 * b) s)

/-- **Exact cardinality identity `len(set(true)) == count(y, b)` (`check_census` line 266)**:
For EVERY `x, b, shift : ℕ`, putting `(y, h) = rivalState x shift none`, we have
`(shiftedRivalStates x b shift).card = rivalCensusCount y b`! -/
theorem card_shiftedRivalStates_eq_census (x b shift : ℕ) :
    (shiftedRivalStates x b shift).card = rivalCensusCount (rivalState x shift none).1 b := by
  let y := (rivalState x shift none).1
  let h := (rivalState x shift none).2
  have himg :
      shiftedRivalStates x b shift =
        (rivalCensusSet y b).image (fun p => (p.1, h + p.2)) := by
    ext z
    simp only [shiftedRivalStates, shiftedToggleSet, rivalCensusSet, Finset.mem_image,
      Finset.mem_insert, Finset.mem_range]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases hs with rfl | ⟨u, hu, rfl⟩
      · refine ⟨rivalState y (2 * b) none, ⟨none, Or.inl rfl, rfl⟩, ?_⟩
        simpa [y, h] using (rivalState_add_none x shift (2 * b)).symm
      · refine ⟨rivalState y (2 * b) (some u), ⟨some u, Or.inr ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
        simpa [y, h] using (rivalState_add_some x shift (2 * b) u).symm
    · rintro ⟨w, ⟨s, hs, rfl⟩, rfl⟩
      rcases hs with rfl | ⟨u, hu, rfl⟩
      · refine ⟨none, Or.inl rfl, ?_⟩
        simpa [y, h] using rivalState_add_none x shift (2 * b)
      · refine ⟨some (shift + u), Or.inr ⟨u, hu, rfl⟩, ?_⟩
        simpa [y, h] using rivalState_add_some x shift (2 * b) u
  rw [himg, rivalCensusCount]
  apply Finset.card_image_of_injective
  intro ⟨z₁, e₁⟩ ⟨z₂, e₂⟩ hEq
  simp only [Prod.mk.injEq] at hEq ⊢
  exact ⟨hEq.1, Nat.add_left_cancel hEq.2⟩

/-- **Affine `2 ^ L`-periodicity of toggled rival trajectories**:
For all `t ≤ L`, all `y₀, q : ℕ`, and every toggle schedule `s : Option ℕ`,
`rivalState (y₀ + 2 ^ L * q) t s = (z₀ + 2 ^ (L - t) * 3 ^ e₀ * q, e₀)` where
`(z₀, e₀) = rivalState y₀ t s`. -/
theorem rivalState_add_two_pow_mul_le
    (y₀ L q : ℕ) (s : Option ℕ) :
    ∀ t ≤ L,
      rivalState (y₀ + 2 ^ L * q) t s =
        let p := rivalState y₀ t s
        (p.1 + 2 ^ (L - t) * 3 ^ p.2 * q, p.2) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp [rivalState]
  | succ t ih =>
    intro ht
    have hprev := ih (le_of_lt ht)
    let z₀ := (rivalState y₀ t s).1
    let e₀ := (rivalState y₀ t s).2
    let Q := 2 ^ (L - (t + 1)) * 3 ^ e₀ * q
    have hpow : 2 ^ (L - t) * 3 ^ e₀ * q = 2 * Q := by
      have hsub : L - t = (L - (t + 1)) + 1 := by omega
      dsimp [Q]
      rw [hsub, pow_succ']
      ring
    simp only [rivalState, hprev]
    change (let r := rivalStep (z₀ + 2 ^ (L - t) * 3 ^ e₀ * q) (decide (s = some t))
            (r.1, e₀ + r.2)) =
           (let r₀ := rivalStep z₀ (decide (s = some t))
            (r₀.1 + 2 ^ (L - (t + 1)) * 3 ^ (e₀ + r₀.2) * q, e₀ + r₀.2))
    rw [hpow]
    unfold rivalStep
    dsimp only
    let z₀' := if decide (s = some t) then z₀ ^^^ 1 else z₀
    have hz' :
        (if decide (s = some t) then (z₀ + 2 * Q) ^^^ 1 else z₀ + 2 * Q) = z₀' + 2 * Q := by
      dsimp [z₀']
      split_ifs
      · exact add_two_mul_xor_one z₀ Q
      · rfl
    rw [hz']
    have hmod : (z₀' + 2 * Q) % 2 = z₀' % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one z₀' with hpar | hpar
    · have hpar' : (z₀' + 2 * Q) % 2 = 0 := by omega
      rw [T₁_even hpar', T₁_even hpar, hmod, hpar]
      have hdiv : (z₀' + 2 * Q) / 2 = z₀' / 2 + Q := by omega
      rw [hdiv]
      simp [Q]
    · have hpar' : (z₀' + 2 * Q) % 2 = 1 := by omega
      rw [T₁_odd hpar', T₁_odd hpar, hmod, hpar]
      have hdiv : (3 * (z₀' + 2 * Q) + 1) / 2 = (3 * z₀' + 1) / 2 + 3 * Q := by omega
      rw [hdiv]
      ext
      · dsimp [Q]
        rw [pow_succ]
        ring
      · rfl

/-- Specialization at `t = L`:
`rivalState (y₀ + 2 ^ L * q) L s = (z₀ + 3 ^ e₀ * q, e₀)` where `(z₀, e₀) = rivalState y₀ L s`. -/
theorem rivalState_add_two_pow_mul (y₀ L q : ℕ) (s : Option ℕ) :
    rivalState (y₀ + 2 ^ L * q) L s =
      let p := rivalState y₀ L s
      (p.1 + 3 ^ p.2 * q, p.2) := by
  simpa using rivalState_add_two_pow_mul_le y₀ L q s L (le_refl L)

/-- **`2 ^ (2 * b)`-periodicity of `rivalCensusCount`**:
Adding any multiple of `2 ^ (2 * b)` preserves equality between every pair of rival affine forms,
so `rivalCensusCount (y₀ + 2 ^ (2 * b) * q) b = rivalCensusCount y₀ b`! -/
theorem rivalCensusCount_add_two_pow_mul (y₀ b q : ℕ) :
    rivalCensusCount (y₀ + 2 ^ (2 * b) * q) b = rivalCensusCount y₀ b := by
  unfold rivalCensusCount rivalCensusSet
  have himg :
      (insert (none : Option ℕ) ((Finset.range b).image some)).image
        (fun s => rivalState (y₀ + 2 ^ (2 * b) * q) (2 * b) s) =
      ((insert (none : Option ℕ) ((Finset.range b).image some)).image
        (fun s => rivalState y₀ (2 * b) s)).image
        (fun p => (p.1 + 3 ^ p.2 * q, p.2)) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun s _ => ?_
    exact rivalState_add_two_pow_mul y₀ (2 * b) q s
  rw [himg]
  apply Finset.card_image_of_injective
  intro ⟨z₁, e₁⟩ ⟨z₂, e₂⟩ hEq
  simp only [Prod.mk.injEq] at hEq ⊢
  rcases hEq with ⟨hz, rfl⟩
  exact ⟨Nat.add_right_cancel hz, rfl⟩

theorem rivalCensusCount_mod (y b : ℕ) :
    rivalCensusCount y b = rivalCensusCount (y % 2 ^ (2 * b)) b := by
  conv_lhs => rw [← Nat.mod_add_div y (2 ^ (2 * b))]
  exact rivalCensusCount_add_two_pow_mul (y % 2 ^ (2 * b)) b (y / 2 ^ (2 * b))

/-- Explicit bijective affine permutation on `ZMod (2 ^ (2 * b))` induced by
`u ↦ T₁^[shift] r + 3 ^ (oddCount r shift) * u` (since `gcd(3, 2) = 1`, `3` is invertible in
`ZMod (2 ^ (2 * b))` with inverse `((2 ^ (2 * b) + 1) / 3)` or via modular inverse; wait: even
cleaner, `2 ^ (2 * b) = 4 ^ b ≡ 1 (mod 3)`, so `3 * ((4 ^ b - 1) / 3)`? No: `2 ^ (2 * b) = 4 ^ b`,
so `2 * 4 ^ b + 1 = 2 * 2 ^ (2 * b) + 1` is ALWAYS divisible by `3` because `2 * 1 + 1 = 3`!). -/
def invThreeModFourPow (b : ℕ) : ℕ :=
  (2 * 2 ^ (2 * b) + 1) / 3

theorem three_mul_invThreeModFourPow (b : ℕ) :
    3 * invThreeModFourPow b = 2 * 2 ^ (2 * b) + 1 := by
  unfold invThreeModFourPow
  have hdvd : 3 ∣ 2 * 2 ^ (2 * b) + 1 := by
    induction b with
    | zero => decide
    | succ b ih =>
      rcases ih with ⟨k, hk⟩
      refine ⟨4 * k - 1, ?_⟩
      have hpow : 2 ^ (2 * (b + 1)) = 4 * 2 ^ (2 * b) := by
        rw [Nat.mul_add, pow_add]
        ring
      omega
  exact Nat.mul_div_cancel' hdvd

open Fin.CommRing in
private theorem zmod_natCast_self_of_pos {N : ℕ} (hN : 0 < N) : (N : ZMod N) = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN) with ⟨n, rfl⟩
  change ((n + 1 : ℕ) : Fin (n + 1)) = (0 : Fin (n + 1))
  exact Fin.eq_of_val_eq (by simp)

theorem three_mul_invThreeModFourPow_zmod (b : ℕ) :
    (3 : ZMod (2 ^ (2 * b))) * (invThreeModFourPow b : ZMod (2 ^ (2 * b))) = 1 := by
  have hnat : ((3 * invThreeModFourPow b : ℕ) : ZMod (2 ^ (2 * b))) =
      ((2 * (2 ^ (2 * b)) + 1 : ℕ) : ZMod (2 ^ (2 * b))) :=
    congrArg Nat.cast (three_mul_invThreeModFourPow b)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
    zmod_natCast_self_of_pos (by positivity : 0 < 2 ^ (2 * b))] at hnat
  simpa using hnat

/-- Explicit `Equiv.Perm (ZMod (2 ^ (2 * b)))` witnessing that the affine progression
`u ↦ t₀ + 3 ^ K * u` permutes `ZMod (2 ^ (2 * b))` bijectively! -/
def affineZModPerm (b t₀ K : ℕ) : Equiv.Perm (ZMod (2 ^ (2 * b))) where
  toFun u := (t₀ : ZMod (2 ^ (2 * b))) + ((3 : ZMod (2 ^ (2 * b))) ^ K) * u
  invFun w := (((invThreeModFourPow b : ZMod (2 ^ (2 * b))) ^ K) *
    (w - (t₀ : ZMod (2 ^ (2 * b)))))
  left_inv u := by
    have hinv := three_mul_invThreeModFourPow_zmod b
    have hpow : ((invThreeModFourPow b : ZMod (2 ^ (2 * b))) ^ K) *
        ((3 : ZMod (2 ^ (2 * b))) ^ K) = 1 := by
      rw [← mul_pow, mul_comm _ (3 : ZMod (2 ^ (2 * b))), hinv, one_pow]
    calc ((invThreeModFourPow b : ZMod (2 ^ (2 * b))) ^ K) *
          (((t₀ : ZMod (2 ^ (2 * b))) + ((3 : ZMod (2 ^ (2 * b))) ^ K) * u) -
            (t₀ : ZMod (2 ^ (2 * b))))
        = (((invThreeModFourPow b : ZMod (2 ^ (2 * b))) ^ K) *
            ((3 : ZMod (2 ^ (2 * b))) ^ K)) * u := by ring
      _ = u := by rw [hpow, one_mul]
  right_inv w := by
    have hinv := three_mul_invThreeModFourPow_zmod b
    have hpow : ((3 : ZMod (2 ^ (2 * b))) ^ K) *
        ((invThreeModFourPow b : ZMod (2 ^ (2 * b))) ^ K) = 1 := by
      rw [← mul_pow, hinv, one_pow]
    calc (t₀ : ZMod (2 ^ (2 * b))) + ((3 : ZMod (2 ^ (2 * b))) ^ K) *
          (((invThreeModFourPow b : ZMod (2 ^ (2 * b))) ^ K) *
            (w - (t₀ : ZMod (2 ^ (2 * b)))))
        = (t₀ : ZMod (2 ^ (2 * b))) +
          (((3 : ZMod (2 ^ (2 * b))) ^ K) *
            ((invThreeModFourPow b : ZMod (2 ^ (2 * b))) ^ K)) *
          (w - (t₀ : ZMod (2 ^ (2 * b)))) := by ring
      _ = w := by rw [hpow, one_mul]; ring

/-- Coprime affine map permutation sum over `Finset.range N`. -/
theorem sum_affine_mod_range {β : Type*} [AddCommMonoid β]
    {N w : ℕ} (hN : 0 < N) (hw : Nat.Coprime N w) (t₀ : ℕ) (Ψ : ℕ → β) :
    ∑ v ∈ Finset.range N, Ψ ((t₀ + w * v) % N) = ∑ u ∈ Finset.range N, Ψ u := by
  have hinj : ∀ x ∈ Finset.range N, ∀ y ∈ Finset.range N,
      (t₀ + w * x) % N = (t₀ + w * y) % N → x = y := by
    intro x hx y hy h
    have h1 : t₀ + w * x ≡ t₀ + w * y [MOD N] := h
    have h2 : w * x ≡ w * y [MOD N] := Nat.ModEq.add_left_cancel' t₀ h1
    exact (Nat.ModEq.cancel_left_of_coprime hw h2).eq_of_lt_of_lt
      (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  have himg : (Finset.range N).image (fun v => (t₀ + w * v) % N) = Finset.range N := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨v, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
    · exact le_of_eq (Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h)).symm
  calc ∑ v ∈ Finset.range N, Ψ ((t₀ + w * v) % N)
      = ∑ u ∈ (Finset.range N).image (fun v => (t₀ + w * v) % N), Ψ u :=
        (Finset.sum_image hinj).symm
    _ = ∑ u ∈ Finset.range N, Ψ u := by rw [himg]

/-- Explicit affine formula for the intermediate main state `(rivalState x shift none).1` on
starts `x = 2 ^ (shift + 2 * b) * M + v * 2 ^ shift + r`. -/
theorem rivalState_shift_high_start (b shift M v r : ℕ) :
    (rivalState (2 ^ (shift + 2 * b) * M + v * 2 ^ shift + r) shift none).1 =
      T₁^[shift] r + 3 ^ oddCount r shift * (v + 2 ^ (2 * b) * M) := by
  have hx : 2 ^ (shift + 2 * b) * M + v * 2 ^ shift + r =
      r + 2 ^ shift * (v + 2 ^ (2 * b) * M) := by
    rw [pow_add]
    ring
  rw [hx, rivalState_none, iterate_add_two_pow_mul]

/-- **Symbolic Conditional Rival-Class Census Sum Invariance (`W2048` §7 `check_census`)**:
For EVERY `b, shift, M, r : ℕ` (in particular `M ≥ 1` and `r < 2 ^ shift`) and EVERY observable
`Φ : ℕ → β`, summing `Φ` of the shifted rival class count over `v ∈ Finset.range (2 ^ (2 * b))`
is completely independent of `(M, shift, r)`! -/
theorem census_sum_shift_invariant {β : Type*} [AddCommMonoid β]
    (b shift M r : ℕ) (Φ : ℕ → β) :
    ∑ v ∈ Finset.range (2 ^ (2 * b)),
      Φ (shiftedRivalStates (2 ^ (shift + 2 * b) * M + v * 2 ^ shift + r) b shift).card =
    ∑ u ∈ Finset.range (2 ^ (2 * b)), Φ (rivalCensusCount u b) := by
  have hpoint : ∀ v,
      (shiftedRivalStates (2 ^ (shift + 2 * b) * M + v * 2 ^ shift + r) b shift).card =
        rivalCensusCount ((T₁^[shift] r + 3 ^ oddCount r shift * v) % 2 ^ (2 * b)) b := by
    intro v
    rw [card_shiftedRivalStates_eq_census, rivalState_shift_high_start, rivalCensusCount_mod]
    congr 1
    have hmul :
        T₁^[shift] r + 3 ^ oddCount r shift * (v + 2 ^ (2 * b) * M) =
          (T₁^[shift] r + 3 ^ oddCount r shift * v) + 2 ^ (2 * b) * (3 ^ oddCount r shift * M) := by
      ring
    rw [hmul, Nat.add_mul_mod_self_left]
  simp_rw [hpoint]
  exact sum_affine_mod_range
    (N := 2 ^ (2 * b)) (w := 3 ^ oddCount r shift)
    (by positivity)
    (Nat.Coprime.pow (2 * b) (oddCount r shift) (by decide : Nat.Coprime 2 3))
    (T₁^[shift] r)
    (fun u => Φ (rivalCensusCount u b))

/-- **Symbolic Conditional Rival-Class Histogram Shift-Invariance (`W2048` §7 `got == ref`
line 269)**:
For EVERY `b, shift, M, r, target : ℕ` (including `M ≥ 1`, `r < 2 ^ shift`) and any reference
high prefix `M_ref` (such as `2 ^ 24 = 2 ^ (2 * b) * 2 ^ (24 - 2 * b)` in `check_census` line 256),
the exact multiplicity of `target` among `{shiftedRivalStates (2 ^ (shift + 2 * b) * M + v * 2 ^ shift + r) b shift | v < 2 ^ (2 * b)}`
equals the reference multiplicity `#{v < 2 ^ (2 * b) | rivalCensusCount (2 ^ (2 * b) * M_ref + v) b = target}`! -/
theorem census_histogram_shift_invariant
    (b shift M M_ref r target : ℕ) :
    ((Finset.range (2 ^ (2 * b))).filter (fun v =>
      (shiftedRivalStates (2 ^ (shift + 2 * b) * M + v * 2 ^ shift + r) b shift).card =
        target)).card =
    ((Finset.range (2 ^ (2 * b))).filter (fun v =>
      rivalCensusCount (2 ^ (2 * b) * M_ref + v) b = target)).card := by
  have h1 := census_sum_shift_invariant b shift M r
    (fun c => if c = target then (1 : ℕ) else 0)
  have h2 :
      (∑ u ∈ Finset.range (2 ^ (2 * b)),
        if rivalCensusCount u b = target then (1 : ℕ) else 0) =
      (∑ v ∈ Finset.range (2 ^ (2 * b)),
        if rivalCensusCount (2 ^ (2 * b) * M_ref + v) b = target then (1 : ℕ) else 0) := by
    refine sum_congr rfl fun v _ => ?_
    rw [Nat.add_comm, rivalCensusCount_add_two_pow_mul]
  rw [Finset.card_filter, Finset.card_filter, h1, h2]

/-!
### Executable Boolean Checkers & In-Kernel `decide +kernel` Certificates (`W2048` §7)
-/

/-- Boolean checker reproducing all assertions of `check_blocks` on `(v, h)` (`W2048`
lines 204–215). -/
def checkBlocksPair (h i : ℕ) : Bool :=
  let v := h * i
  let intervals := sortedBlocks v h
  let rec contig (cur : ℕ) : List (ℕ × ℕ × ℕ) → Option ℕ
    | [] => some cur
    | (st, sz, col) :: rest =>
        if st == cur && col < 5 && h / 2 ≤ sz && st + 2 * sz ≤ v then
          contig (st + sz) rest
        else
          none
  let rec pairwiseColor : List (ℕ × ℕ × ℕ) → Bool
    | [] => true
    | (a, r, c) :: rest =>
        rest.all (fun ⟨b, _, d⟩ => if c == d then decide (a + 2 * r ≤ b) else true) &&
        pairwiseColor rest
  match contig 0 intervals with
  | none => false
  | some stop =>
      (stop == v - h) &&
      pairwiseColor intervals &&
      (List.range h).all (fun du =>
        let u : ℤ := (v + du : ℕ)
        decide (u - 2 * (h : ℤ) < max 0 ((v : ℤ) - (h : ℤ))))

/-- Boolean checker reproducing all assertions of `check_budgets` for scale count `k` at `D = 256`
(`W2048` lines 221–236). -/
def checkBudgetsAt (k : ℕ) : Bool :=
  let D := 256
  let sweep := sweepIndices k
  let durOk := decide ((sweep.map (fun i => D ^ (k - 1 - i))).sum < 4 * D ^ (k - 1))
  let lossOk := (List.range k).all (fun j =>
    let numSum := ((sweep.filter (fun i => decide (j < i))).map
      (fun i => 4 ^ (k - 1 - (i - j)))).sum
    decide (numSum < 8 * 4 ^ (k - 1)))
  let grpOk :=
    (coalesceGroups k (0, SideSign.neg) ==
      some ((Finset.range k).image (fun j => (j, SideSign.neg)))) &&
    (coalesceGroups k (0, SideSign.pos) ==
      some ((Finset.range k).image (fun j => (j, SideSign.pos))))
  durOk && lossOk && grpOk

/-- Boolean checker reproducing `check_census` for `(b, shift, r)` (`W2048` lines 256–269). -/
def checkCensusCase (b shift r : ℕ) : Bool :=
  let N := 2 ^ (2 * b)
  let base := 2 ^ 24
  let perStartOk := (List.range N).all (fun v =>
    let x := base + v * 2 ^ shift + r
    let y := (rivalState x shift none).1
    (shiftedRivalStates x b shift).card == rivalCensusCount y b)
  let histOk := (List.range (b + 2)).all (fun target =>
    ((List.range N).filter (fun v =>
      let x := base + v * 2 ^ shift + r
      (shiftedRivalStates x b shift).card == target)).length ==
    ((List.range N).filter (fun v =>
      rivalCensusCount (base + v) b == target)).length)
  perStartOk && histOk

/-- In-kernel `decide +kernel` certificate verifying `check_blocks` across `h ∈ {2, 4, 6, 8}` and
`i ∈ [0, 16]` (68 grid multiples, 340 observation dates). -/
theorem check_blocks_certificate :
    ([2, 4, 6, 8].all (fun h => (List.range 17).all (fun i => checkBlocksPair h i))) = true := by
  decide +kernel

/-- In-kernel `decide +kernel` certificate verifying `check_budgets` (`D = 256`) for `k ∈ [1, 10]`. -/
theorem check_budgets_certificate :
    (((List.range 10).map (· + 1)).all checkBudgetsAt) = true := by
  decide +kernel

/-- In-kernel `decide +kernel` certificate verifying `check_census` across `b ∈ {1, 2}`,
`shift ∈ {0, 1, 2}`, and all `r < 2 ^ shift` (14 `(b, shift, r)` tables, 140 conditional census
trajectories). -/
theorem check_census_certificate :
    ([1, 2].all (fun b =>
      (List.range 3).all (fun shift =>
        (List.range (2 ^ shift)).all (fun r => checkCensusCase b shift r)))) = true := by
  decide +kernel

end BilateralRivalScales
end Collatz
