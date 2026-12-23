import Collatz.Affine
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Floor.Ring

/-!
# One Shared Binomial Predicts the Later Label Vector and One-Letter Influences (`W1951` / `N4679`)

Machine-checked formalization of the discrete binomial threshold derivative calculus, scaled-floor
`T₁` progression slope & `4 ρ < β²` arithmetic slack algebra, fair binary-filtration martingale
influence orthogonality (Parseval / Doob $L^2$ identity), and ordered `{0, 1}^r` total-variation
reduction from **`W1951`** (*"One shared binomial predicts the later label vector throughout an
actual parity prefix and gives the one-letter influences"*, Tú Nguyễn Phan Mạnh · P84 / TK516 on
`N4679`, inbox `#13831`).

## Main Results (`namespace Collatz.SharedBinomialInfluences`)

1. **§1 & Replay Lines 177–184 — Discrete Binomial Threshold Influence Identity (`widehat D_l`)**:
   - `chooseInt`, `binomAtom`, `binomThresholdSum`: integer-indexed binomial coefficients
     (vanishing off `[0, n]`), fair binomial atoms `b_h(k) = 2 ^ (-h) * chooseInt h k`
     (`sum_binomAtom_eq_one`), and next-bit threshold sums.
   - `binomThresholdSum_diff_eq`: for all `N ≥ 1`, `t : ℤ`, and `η ∈ {1, -1}`,
     `binomThresholdSum N t η 1 - binomThresholdSum N t η 0 =
       η * chooseInt (N - 1) (t - (if η = -1 then 1 else 0))`.
   - `predicted_influence_half_diff`: normalized half-difference influence identity (`W1951` line 68)
     for `l < 2 * v`.
   - `binomThresholdSum_pascal_martingale`: Pascal martingale consistency between level `l`
     (`N` remaining coins) and level `l + 1` (`N - 1` remaining coins after revealing fair bit
     `a ∈ {0, 1}`).

2. **§2 & Replay Lines 185–201 — Scaled-Floor `T₁` Progression Slope & `4 ρ < β²` Slack Algebra**:
   - `scaled_floor_add_two_pow`:
     `⌊3 ^ a * ((z + 2 ^ n) + θ)⌋₊ = ⌊3 ^ a * (z + θ)⌋₊ + 3 ^ a * 2 ^ n` for `0 ≤ θ`.
   - `parityVector_add_three_pow_mul_two_pow`, `oddCount_add_three_pow_mul_two_pow`,
     `iterate_T₁_add_three_pow_mul_two_pow`, `scaled_floor_progression_modulus`:
     `T₁^[n] (x₀ + 3 ^ a * 2 ^ n) = T₁^[n] x₀ + 3 ^ (oddCount x₀ n + a)`.
   - `floor_progression_drift_lt`, `floor_progression_drift_le`: for all `u ≥ 0` and `x₀ = ⌊u⌋₊`,
     `|(T₁^[n] x₀ : ℝ) - (3 ^ (oddCount x₀ n) * u) / 2 ^ n| < 3 ^ (oddCount x₀ n)` (and `≤`).
   - `slack_equiv_of_add_eq_two`, `collatz_slack_equiv`,
     `zero_point_zero_four_three_lt_betaCollatz_sq_div_four`:
     `2 * α * ρ < β * (β - 2 * ρ) ↔ 4 * ρ < β ^ 2` whenever `α + β = 2`, and unconditional kernel
     verification `(0.043 : ℝ) < (2 - Real.log 3 / Real.log 2) ^ 2 / 4` via `3 ^ 1000 < 2 ^ 1585`.

3. **§4 Eq. (2) — Fair Binary-Filtration Martingale Influence Orthogonality (`W1951` line 166)**:
   - `Cube`, `expectCube`, `condExpCube`, `influenceCube`: uniform binary cube `Fin n → Bool`,
     conditional expectation at filtration depth `l` (`condExpCube_eq_filter_sum`), and one-letter
     half-difference influence.
   - `influenceCube_sub`, `condExpCube_martingale_step`, `martingale_increment_eq_sign_mul_influence`:
     linearity of influences and exact increment representation
     `M_{l + 1}(ω) - M_l(ω) = (±1) * D_l(ω)`.
   - `martingale_influence_parseval`, `martingale_influence_diff_parseval`,
     `martingale_influence_diff_sq_le`: exact Parseval / Doob $L^2$ orthogonality identity
     `𝔼[∑_l (D_l(F) - D_l(G))²] + (𝔼[F] - 𝔼[G])² = 𝔼[(F - G)²]` and resulting inequality.

4. **§4 Eq. (1) — Ordered `{0, 1}^r` Vector Total-Variation Bound (`W1951` lines 168–171)**:
   - `IsOrderedVec`, `isOrderedVecBool`, `stepVec`, `isOrderedVec_iff_existsUnique_stepVec`,
     `card_orderedVec`: exact characterization of ordered Boolean vectors by the `r + 1` canonical
     step vectors `stepVec r k` (`0 ≤ k ≤ r`).
   - `tvDist_le_sum_marginal_add_offOrder`: for any distributions `μ, ν` on `Fin r → Bool`,
     `tvDist μ ν ≤ (∑ i : Fin r, |marginal μ i - marginal ν i|) + (r + 1) * (offOrderProb μ + offOrderProb ν)`.
   - `common_threshold_adjacent_decrease`, `offOrderProb_le_sum_adjacent_decrease`: for any shared
     scalar random variable `Z` and thresholds `t₁, t₂`,
     `Pr(Z > t₁ ∧ Z ≤ t₂) = max 0 (Pr(Z > t₁) - Pr(Z > t₂))` even when `t₁, t₂` cross, plus the
     adjacent-decrease union bound for `offOrderProb`.
-/

namespace Collatz.SharedBinomialInfluences

open Collatz.Cycles Collatz.Affine

/-! ## §1. Exact Discrete Binomial Threshold Influence Identity (`W1951` §1 & Replay) -/

/-- Integer-indexed binomial coefficient (`W1951` line 64 & replay line 179), equal to
`Nat.choose n k` for `0 ≤ k ≤ n` and `0` off the support. -/
def chooseInt (n : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k ∧ k ≤ (n : ℤ) then (Nat.choose n (Int.toNat k) : ℤ) else 0

/-- Fair binomial atom `b_h(k) = 2 ^ (-h) * chooseInt h k` (`W1951` line 64). -/
noncomputable def binomAtom (h : ℕ) (k : ℤ) : ℝ :=
  (2 : ℝ) ^ (-(h : ℤ)) * (chooseInt h k : ℝ)

/-- Binomial threshold sum given revealed next-step parity bit `a ∈ {0, 1}` (`W1951` line 183):
`∑_{j = 0}^{N - 1} C(N - 1, j) * 1_{η * (j + a - t) > 0}`. -/
def binomThresholdSum (N : ℕ) (t η : ℤ) (a : ℕ) : ℤ :=
  ∑ j ∈ Finset.range N,
    if η * ((j : ℤ) + (a : ℤ) - t) > 0 then (Nat.choose (N - 1) j : ℤ) else 0

@[simp] lemma chooseInt_natCast_of_le {n k : ℕ} (hk : k ≤ n) :
    chooseInt n (k : ℤ) = (Nat.choose n k : ℤ) := by
  unfold chooseInt
  have hcond : (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ (n : ℤ) := ⟨Nat.cast_nonneg k, by exact_mod_cast hk⟩
  rw [if_pos hcond, Int.toNat_natCast]

lemma chooseInt_eq_zero_of_lt_zero (n : ℕ) {k : ℤ} (hk : k < 0) : chooseInt n k = 0 := by
  unfold chooseInt
  rw [if_neg (by omega)]

lemma chooseInt_eq_zero_of_gt (n : ℕ) {k : ℤ} (hk : (n : ℤ) < k) : chooseInt n k = 0 := by
  unfold chooseInt
  rw [if_neg (by omega)]

lemma chooseInt_nonneg (n : ℕ) (k : ℤ) : 0 ≤ chooseInt n k := by
  unfold chooseInt
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

lemma two_zpow_neg_eq_inv_pow (h : ℕ) : (2 : ℝ) ^ (-(h : ℤ)) = ((2 : ℝ) ^ h)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

lemma binomAtom_nonneg (h : ℕ) (k : ℤ) : 0 ≤ binomAtom h k := by
  unfold binomAtom
  rw [two_zpow_neg_eq_inv_pow]
  refine mul_nonneg (by positivity) ?_
  exact_mod_cast chooseInt_nonneg h k

/-- The fair binomial atoms `binomAtom h j` (`0 ≤ j ≤ h`) sum to `1`. -/
theorem sum_binomAtom_eq_one (h : ℕ) :
    ∑ j ∈ Finset.range (h + 1), binomAtom h (j : ℤ) = 1 := by
  unfold binomAtom
  rw [← Finset.mul_sum, two_zpow_neg_eq_inv_pow]
  have hsum : ∑ j ∈ Finset.range (h + 1), (chooseInt h (j : ℤ) : ℝ) = (2 : ℝ) ^ h := by
    have hcongr :
        ∑ j ∈ Finset.range (h + 1), (chooseInt h (j : ℤ) : ℝ) =
          ∑ j ∈ Finset.range (h + 1), ((Nat.choose h j : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [chooseInt_natCast_of_le (by omega)]
      norm_cast
    rw [hcongr]
    exact_mod_cast Nat.sum_range_choose h
  rw [hsum, inv_mul_cancel₀ (by positivity)]

/-- **`W1951` §1 & Replay Line 184 Exact Discrete Binomial Threshold Derivative Identity:**
For every `N ≥ 1`, integer threshold `t : ℤ`, and orientation sign `η ∈ {1, -1}`, shifting the
revealed bit from `a = 0` to `a = 1` changes `binomThresholdSum N t η a` by exactly
`η * chooseInt (N - 1) (t - 1_{η = -1})`. -/
theorem binomThresholdSum_diff_eq {N : ℕ} (hN : 1 ≤ N) (t : ℤ) {η : ℤ}
    (hη : η = 1 ∨ η = -1) :
    binomThresholdSum N t η 1 - binomThresholdSum N t η 0 =
      η * chooseInt (N - 1) (t - (if η = -1 then 1 else 0)) := by
  unfold binomThresholdSum
  rw [← Finset.sum_sub_distrib]
  rcases hη with rfl | rfl
  · simp only [ (by decide : (1 : ℤ) ≠ -1), ↓reduceIte, sub_zero, one_mul, Nat.cast_one,
      Nat.cast_zero, add_zero]
    by_cases ht : 0 ≤ t ∧ t ≤ ((N - 1 : ℕ) : ℤ)
    · let k : ℕ := Int.toNat t
      have hk_cast : (k : ℤ) = t := Int.toNat_of_nonneg ht.1
      have hk_mem : k ∈ Finset.range N := by
        rw [Finset.mem_range]
        omega
      rw [Finset.sum_eq_single k]
      · have hpos1 : (k : ℤ) + 1 - t > 0 := by omega
        have hpos0 : ¬ ((k : ℤ) - t > 0) := by omega
        rw [if_pos hpos1, if_neg hpos0, sub_zero]
        unfold chooseInt
        rw [if_pos ht]
      · intro j _ hjk
        have hjt : (j : ℤ) ≠ t := by omega
        by_cases hgt : (j : ℤ) - t > 0
        · rw [if_pos (by omega), if_pos hgt, sub_self]
        · rw [if_neg (by omega), if_neg hgt, sub_self]
      · intro hk_not
        exact False.elim (hk_not hk_mem)
    · unfold chooseInt
      rw [if_neg ht]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hjt : (j : ℤ) ≠ t := by omega
      by_cases hgt : (j : ℤ) - t > 0
      · rw [if_pos (by omega), if_pos hgt, sub_self]
      · rw [if_neg (by omega), if_neg hgt, sub_self]
  · simp only [↓reduceIte, neg_one_mul, Nat.cast_one, Nat.cast_zero, add_zero]
    by_cases ht : 0 ≤ t - 1 ∧ t - 1 ≤ ((N - 1 : ℕ) : ℤ)
    · let k : ℕ := Int.toNat (t - 1)
      have hk_cast : (k : ℤ) = t - 1 := Int.toNat_of_nonneg ht.1
      have hk_mem : k ∈ Finset.range N := by
        rw [Finset.mem_range]
        omega
      rw [Finset.sum_eq_single k]
      · have hneg1 : ¬ (-((k : ℤ) + 1 - t) > 0) := by omega
        have hpos0 : -((k : ℤ) - t) > 0 := by omega
        rw [if_neg hneg1, if_pos hpos0, zero_sub]
        unfold chooseInt
        rw [if_pos ht]
      · intro j _ hjk
        have hjt : (j : ℤ) ≠ t - 1 := by omega
        by_cases hgt : -((j : ℤ) - t) > 0
        · rw [if_pos (by omega), if_pos hgt, sub_self]
        · rw [if_neg (by omega), if_neg hgt, sub_self]
      · intro hk_not
        exact False.elim (hk_not hk_mem)
    · unfold chooseInt
      rw [if_neg ht, neg_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hjt : (j : ℤ) ≠ t - 1 := by omega
      by_cases hgt : -((j : ℤ) - t) > 0
      · rw [if_pos (by omega), if_pos hgt, sub_self]
      · rw [if_neg (by omega), if_neg hgt, sub_self]

/-- **`W1951` §1 Eq. Line 68 Normalized Half-Difference Influence Formula (`widehat D_l`):**
For any `l < 2 * v`, integer threshold `c_l : ℤ`, and orientation sign `η ∈ {1, -1}`, the
half-difference between the `a = 1` and `a = 0` conditional binomial probabilities equals
`(η / 2) * b_{2v - l - 1}(c_l - 1_{η = -1})`. -/
theorem predicted_influence_half_diff {v l : ℕ} (hl : l < 2 * v) (c_l : ℤ) {η : ℤ}
    (hη : η = 1 ∨ η = -1) :
    (((binomThresholdSum (2 * v - l) c_l η 1 : ℝ) *
          (2 : ℝ) ^ (-((2 * v - l - 1 : ℕ) : ℤ))) -
        ((binomThresholdSum (2 * v - l) c_l η 0 : ℝ) *
          (2 : ℝ) ^ (-((2 * v - l - 1 : ℕ) : ℤ)))) / 2 =
      ((η : ℝ) / 2) * binomAtom (2 * v - l - 1) (c_l - (if η = -1 then 1 else 0)) := by
  have hN : 1 ≤ 2 * v - l := by omega
  have hdiff := binomThresholdSum_diff_eq hN c_l hη
  have hdiffR :
      (binomThresholdSum (2 * v - l) c_l η 1 : ℝ) -
          (binomThresholdSum (2 * v - l) c_l η 0 : ℝ) =
        (η : ℝ) * (chooseInt (2 * v - l - 1) (c_l - (if η = -1 then 1 else 0)) : ℝ) := by
    exact_mod_cast hdiff
  unfold binomAtom
  calc
    (((binomThresholdSum (2 * v - l) c_l η 1 : ℝ) *
          (2 : ℝ) ^ (-((2 * v - l - 1 : ℕ) : ℤ))) -
        ((binomThresholdSum (2 * v - l) c_l η 0 : ℝ) *
          (2 : ℝ) ^ (-((2 * v - l - 1 : ℕ) : ℤ)))) / 2
      = (((binomThresholdSum (2 * v - l) c_l η 1 : ℝ) -
            (binomThresholdSum (2 * v - l) c_l η 0 : ℝ)) *
          (2 : ℝ) ^ (-((2 * v - l - 1 : ℕ) : ℤ))) / 2 := by ring
    _ = (((η : ℝ) * (chooseInt (2 * v - l - 1) (c_l - (if η = -1 then 1 else 0)) : ℝ)) *
          (2 : ℝ) ^ (-((2 * v - l - 1 : ℕ) : ℤ))) / 2 := by rw [hdiffR]
    _ = ((η : ℝ) / 2) *
          ((2 : ℝ) ^ (-((2 * v - l - 1 : ℕ) : ℤ)) *
            (chooseInt (2 * v - l - 1) (c_l - (if η = -1 then 1 else 0)) : ℝ)) := by ring

/-- **Pascal Martingale Consistency (`W1951` §4 line 166):**
Summing the `a = 0` and `a = 1` threshold counts over `N - 1` remaining fair coins recovers
the unconditioned threshold count over `N` fair coins (`B_N = a + B_{N - 1}`). -/
theorem binomThresholdSum_pascal_martingale {N : ℕ} (hN : 1 ≤ N) (t η : ℤ) :
    binomThresholdSum N t η 0 + binomThresholdSum N t η 1 =
      binomThresholdSum (N + 1) t η 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  unfold binomThresholdSum
  simp only [Nat.add_sub_cancel, Nat.cast_zero, add_zero, Nat.cast_one]
  rw [Finset.sum_range_succ' _ (m + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_zero, zero_sub, Nat.cast_one]
  have hsplit :
      (∑ k ∈ Finset.range (m + 1),
          if η * (↑(k + 1) - t) > 0 then (Nat.choose (m + 1) (k + 1) : ℤ) else 0) =
        (∑ k ∈ Finset.range (m + 1),
            if η * (↑(k + 1) - t) > 0 then (Nat.choose m k : ℤ) else 0) +
          (∑ k ∈ Finset.range (m + 1),
            if η * (↑(k + 1) - t) > 0 then (Nat.choose m (k + 1) : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [Nat.choose_succ_succ m k]
      push_cast
      ring
    · simp
  rw [hsplit]
  have hshift1 :
      (∑ k ∈ Finset.range (m + 1),
          if η * (↑(k + 1) - t) > 0 then (Nat.choose m k : ℤ) else 0) =
        ∑ j ∈ Finset.range (m + 1),
          if η * ((j : ℤ) + 1 - t) > 0 then (Nat.choose m j : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  have hshift0 :
      (∑ j ∈ Finset.range (m + 1),
          if η * ((j : ℤ) - t) > 0 then (Nat.choose m j : ℤ) else 0) =
        (∑ k ∈ Finset.range (m + 1),
            if η * (↑(k + 1) - t) > 0 then (Nat.choose m (k + 1) : ℤ) else 0) +
          (if η * -t > 0 then (1 : ℤ) else 0) := by
    rw [Finset.sum_range_succ' _ m]
    simp only [Nat.choose_zero_right, Nat.cast_zero, zero_sub, Nat.cast_one]
    rw [Finset.sum_range_succ _ m]
    simp
  rw [hshift1, hshift0]
  ring

/-! ## §2. Exact Scaled-Floor `T₁` Progression Slope & `4 ρ < β²` Slack Equivalence (`W1951` §2) -/

/-- Exact scaled-floor shift along a `2 ^ n` progression (`W1951` §1 line 26 & §2 line 93):
for `0 ≤ θ`, `⌊3 ^ a * ((z + 2 ^ n) + θ)⌋₊ = ⌊3 ^ a * (z + θ)⌋₊ + 3 ^ a * 2 ^ n`. -/
theorem scaled_floor_add_two_pow (a z n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    Nat.floor ((3 : ℝ) ^ a * (((z + 2 ^ n : ℕ) : ℝ) + θ)) =
      Nat.floor ((3 : ℝ) ^ a * ((z : ℝ) + θ)) + 3 ^ a * 2 ^ n := by
  have hnonneg : 0 ≤ (3 : ℝ) ^ a * ((z : ℝ) + θ) := by positivity
  have hrew :
      (3 : ℝ) ^ a * (((z + 2 ^ n : ℕ) : ℝ) + θ) =
        (3 : ℝ) ^ a * ((z : ℝ) + θ) + ((3 ^ a * 2 ^ n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hrew, Nat.floor_add_natCast hnonneg]

/-- Shifting by `3 ^ a * 2 ^ n` preserves the length-`n` parity vector. -/
theorem parityVector_add_three_pow_mul_two_pow (x₀ a n : ℕ) :
    parityVector (x₀ + 3 ^ a * 2 ^ n) n = parityVector x₀ n := by
  apply parityVector_eq_of_modEq
  have hcomm : x₀ + 3 ^ a * 2 ^ n = x₀ + 2 ^ n * 3 ^ a := by ring
  rw [hcomm]
  unfold Nat.ModEq
  simp

/-- Shifting by `3 ^ a * 2 ^ n` preserves the length-`n` odd count (`W1951` replay line 199 `k == l`). -/
theorem oddCount_add_three_pow_mul_two_pow (x₀ a n : ℕ) :
    oddCount (x₀ + 3 ^ a * 2 ^ n) n = oddCount x₀ n := by
  apply oddCount_eq_of_modEq
  have hcomm : x₀ + 3 ^ a * 2 ^ n = x₀ + 2 ^ n * 3 ^ a := by ring
  rw [hcomm]
  unfold Nat.ModEq
  simp

/-- **`W1951` §2 Line 94 & Replay Line 199 Exact Progression Modulus:**
`T₁^[n] (x₀ + 3 ^ a * 2 ^ n) = T₁^[n] x₀ + 3 ^ (oddCount x₀ n + a)`. -/
theorem iterate_T₁_add_three_pow_mul_two_pow (x₀ a n : ℕ) :
    T₁^[n] (x₀ + 3 ^ a * 2 ^ n) = T₁^[n] x₀ + 3 ^ (oddCount x₀ n + a) := by
  have hcomm : x₀ + 3 ^ a * 2 ^ n = x₀ + 2 ^ n * 3 ^ a := by ring
  rw [hcomm, iterate_add_two_pow_mul, ← pow_add]

/-- Combined scaled-floor progression modulus (`W1951` §2 line 94 & replay lines 196–199):
for `x₀ = ⌊3 ^ a * (z + θ)⌋₊` and `x₁ = ⌊3 ^ a * ((z + 2 ^ n) + θ)⌋₊` (`0 ≤ θ`),
`oddCount x₁ n = oddCount x₀ n` and `T₁^[n] x₁ = T₁^[n] x₀ + 3 ^ (oddCount x₀ n + a)`. -/
theorem scaled_floor_progression_modulus (a z n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    let x₀ := Nat.floor ((3 : ℝ) ^ a * ((z : ℝ) + θ))
    let x₁ := Nat.floor ((3 : ℝ) ^ a * (((z + 2 ^ n : ℕ) : ℝ) + θ))
    x₁ = x₀ + 3 ^ a * 2 ^ n ∧
      parityVector x₁ n = parityVector x₀ n ∧
      oddCount x₁ n = oddCount x₀ n ∧
      T₁^[n] x₁ = T₁^[n] x₀ + 3 ^ (oddCount x₀ n + a) := by
  dsimp only
  have hx₁ := scaled_floor_add_two_pow a z n hθ
  refine ⟨hx₁, ?_, ?_, ?_⟩
  · rw [hx₁]; exact parityVector_add_three_pow_mul_two_pow _ a n
  · rw [hx₁]; exact oddCount_add_three_pow_mul_two_pow _ a n
  · rw [hx₁]; exact iterate_T₁_add_three_pow_mul_two_pow _ a n

private lemma numer_lt_three_pow_mul_two_pow_local (x n : ℕ) :
    numer x n < 3 ^ oddCount x n * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [numer_succ, oddCount_succ]
    rcases Nat.mod_two_eq_zero_or_one (T₁^[n] x) with h | h
    · rw [h, add_zero, pow_zero, one_mul, zero_mul, add_zero, pow_succ]
      have hpos : 0 < 3 ^ oddCount x n * 2 ^ n := by positivity
      have h2 : 3 ^ oddCount x n * (2 ^ n * 2) = 2 * (3 ^ oddCount x n * 2 ^ n) := by ring
      omega
    · rw [h, pow_one, one_mul, pow_add, pow_one, pow_succ]
      have h3pos : 1 ≤ 3 ^ oddCount x n := Nat.one_le_pow _ _ (by norm_num)
      nlinarith

/-- **`W1951` §2 Line 97 & Replay Line 200 Strict Real Floor-Progression Drift Bound:**
For every `u ≥ 0` with `x₀ = ⌊u⌋₊` and every step count `n : ℕ`,
`|(T₁^[n] x₀ : ℝ) - (3 ^ (oddCount x₀ n) * u) / 2 ^ n| < 3 ^ (oddCount x₀ n)`. -/
theorem floor_progression_drift_lt {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    let x₀ := Nat.floor u
    |(T₁^[n] x₀ : ℝ) - ((3 : ℝ) ^ oddCount x₀ n * u) / (2 : ℝ) ^ n| <
      (3 : ℝ) ^ oddCount x₀ n := by
  dsimp only
  set x₀ : ℕ := Nat.floor u
  set k : ℕ := oddCount x₀ n
  have hfloor_le : (x₀ : ℝ) ≤ u := Nat.floor_le hu
  have hlt_succ : u < (x₀ : ℝ) + 1 := Nat.lt_floor_add_one u
  have haff : (2 : ℝ) ^ n * (T₁^[n] x₀ : ℝ) = (3 : ℝ) ^ k * (x₀ : ℝ) + (numer x₀ n : ℝ) := by
    exact_mod_cast two_pow_mul_iterate x₀ n
  have hnum_nonneg : (0 : ℝ) ≤ (numer x₀ n : ℝ) := Nat.cast_nonneg _
  have hnum_lt : (numer x₀ n : ℝ) < (3 : ℝ) ^ k * (2 : ℝ) ^ n := by
    exact_mod_cast numer_lt_three_pow_mul_two_pow_local x₀ n
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.one_le_two_pow (n := n))
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  rw [abs_lt]
  have hdiff_scaled :
      (2 : ℝ) ^ n * ((T₁^[n] x₀ : ℝ) - ((3 : ℝ) ^ k * u) / (2 : ℝ) ^ n) =
        (numer x₀ n : ℝ) - (3 : ℝ) ^ k * (u - (x₀ : ℝ)) := by
    have hdiv : (2 : ℝ) ^ n * (((3 : ℝ) ^ k * u) / (2 : ℝ) ^ n) = (3 : ℝ) ^ k * u :=
      mul_div_cancel₀ _ (ne_of_gt h2_pos)
    linarith
  constructor
  · have hlow_scaled :
        -((3 : ℝ) ^ k * (2 : ℝ) ^ n) <
          (2 : ℝ) ^ n * ((T₁^[n] x₀ : ℝ) - ((3 : ℝ) ^ k * u) / (2 : ℝ) ^ n) := by
      have h1 : (3 : ℝ) ^ k * (u - (x₀ : ℝ)) < (3 : ℝ) ^ k * 1 :=
        mul_lt_mul_of_pos_left (by linarith) h3_pos
      have h2 : (3 : ℝ) ^ k * 1 ≤ (3 : ℝ) ^ k * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left h2_ge_one h3_pos.le
      linarith
    nlinarith
  · have hhigh_scaled :
        (2 : ℝ) ^ n * ((T₁^[n] x₀ : ℝ) - ((3 : ℝ) ^ k * u) / (2 : ℝ) ^ n) <
          (3 : ℝ) ^ k * (2 : ℝ) ^ n := by
      have h1 : 0 ≤ (3 : ℝ) ^ k * (u - (x₀ : ℝ)) :=
        mul_nonneg h3_pos.le (by linarith)
      linarith
    nlinarith

/-- Non-strict version matching `W1951` replay line 200 `abs(x - 3**k * u / 2**n) <= 3**k`. -/
theorem floor_progression_drift_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    let x₀ := Nat.floor u
    |(T₁^[n] x₀ : ℝ) - ((3 : ℝ) ^ oddCount x₀ n * u) / (2 : ℝ) ^ n| ≤
      (3 : ℝ) ^ oddCount x₀ n :=
  le_of_lt (floor_progression_drift_lt hu n)

/-- Collatz odd-step log slope `α = log₂ 3 = Real.log 3 / Real.log 2`. -/
noncomputable def alphaCollatz : ℝ := Real.log 3 / Real.log 2

/-- Collatz two-step log slack `β = 2 - log₂ 3 = 2 - Real.log 3 / Real.log 2`. -/
noncomputable def betaCollatz : ℝ := 2 - alphaCollatz

/-- **`W1951` §2 Line 110 General Arithmetic Slack Equivalence:**
For any reals `α, β, ρ` satisfying `α + β = 2`,
`2 * α * ρ < β * (β - 2 * ρ) ↔ 4 * ρ < β ^ 2`. -/
theorem slack_equiv_of_add_eq_two {α β ρ : ℝ} (hsum : α + β = 2) :
    2 * α * ρ < β * (β - 2 * ρ) ↔ 4 * ρ < β ^ 2 := by
  have hident : β * (β - 2 * ρ) - 2 * α * ρ = β ^ 2 - 2 * (α + β) * ρ := by ring
  rw [hsum] at hident
  constructor <;> intro h <;> linarith

/-- Collatz instantiation of `W1951` §2 line 110 (`α = log₂ 3`, `β = 2 - log₂ 3`). -/
theorem collatz_slack_equiv (ρ : ℝ) :
    2 * alphaCollatz * ρ < betaCollatz * (betaCollatz - 2 * ρ) ↔
      4 * ρ < betaCollatz ^ 2 := by
  refine slack_equiv_of_add_eq_two ?_
  unfold betaCollatz
  ring

private lemma three_pow_1000_lt_two_pow_1585 : (3 : ℕ) ^ 1000 < 2 ^ 1585 := by
  decide +kernel

/-- Rational upper bound `Real.log 3 / Real.log 2 < 1585 / 1000` certified in the kernel. -/
theorem alphaCollatz_lt : alphaCollatz < (1585 : ℝ) / 1000 := by
  unfold alphaCollatz
  have hpow : (3 : ℝ) ^ (1000 : ℕ) < (2 : ℝ) ^ (1585 : ℕ) := by
    exact_mod_cast three_pow_1000_lt_two_pow_1585
  have hlog : Real.log ((3 : ℝ) ^ (1000 : ℕ)) < Real.log ((2 : ℝ) ^ (1585 : ℕ)) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog2_pos]
  linarith

/-- **`W1951` §1 Line 43 Explicit Slack Threshold Bound:**
`0.043 < β ^ 2 / 4 = (2 - Real.log 3 / Real.log 2) ^ 2 / 4` (`β² / 4 = 0.0430...`). -/
theorem zero_point_zero_four_three_lt_betaCollatz_sq_div_four :
    (0.043 : ℝ) < (2 - Real.log 3 / Real.log 2) ^ 2 / 4 := by
  have hα : Real.log 3 / Real.log 2 < (1585 : ℝ) / 1000 := alphaCollatz_lt
  have hβ : (415 : ℝ) / 1000 < 2 - Real.log 3 / Real.log 2 := by linarith
  have hsq : ((415 : ℝ) / 1000) ^ 2 < (2 - Real.log 3 / Real.log 2) ^ 2 := by nlinarith
  linarith

/-! ## §3. Fair Binary-Filtration Martingale Influence Orthogonality (`W1951` §4 Eq. (2)) -/

/-- Depth-`n` fair binary cube `Cube n = (Fin n → Bool)`. -/
abbrev Cube (n : ℕ) : Type := Fin n → Bool

/-- Uniform expectation on `Cube n`: `𝔼[F] = 2 ^ (-n) * ∑_{ω ∈ {0, 1}^n} F(ω)`. -/
noncomputable def expectCube (n : ℕ) (F : Cube n → ℝ) : ℝ :=
  (2 : ℝ) ^ (-(n : ℤ)) * ∑ ω : Cube n, F ω

/-- Prefix-patching operator freezing the first `l` coordinates to `ω` and taking remaining
coordinates from `τ`. -/
def patchCube {n : ℕ} (l : ℕ) (ω τ : Cube n) : Cube n :=
  fun i => if i.val < l then ω i else τ i

/-- Conditional expectation `𝔼[F | ℱ_l](ω)` at filtration level `l` on `Cube n`.
For `l ≤ n`, `condExpCube_eq_filter_sum` shows this equals the uniform average over all
`2 ^ (n - l)` extensions `ω'` agreeing with `ω` on `i < l`. -/
noncomputable def condExpCube (n : ℕ) (F : Cube n → ℝ) (l : ℕ) (ω : Cube n) : ℝ :=
  expectCube n (fun τ => F (patchCube l ω τ))

/-- One-letter half-difference influence at coordinate `l : Fin n` (`W1951` §1 line 64):
`D_l(F)(ω) = (𝔼[F | ℱ_{l + 1}](ω[l := true]) - 𝔼[F | ℱ_{l + 1}](ω[l := false])) / 2`. -/
noncomputable def influenceCube (n : ℕ) (F : Cube n → ℝ) (l : Fin n) (ω : Cube n) : ℝ :=
  (condExpCube n F (l.val + 1) (Function.update ω l true) -
    condExpCube n F (l.val + 1) (Function.update ω l false)) / 2

lemma card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

lemma expectCube_const (n : ℕ) (c : ℝ) : expectCube n (fun _ => c) = c := by
  unfold expectCube
  rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, two_zpow_neg_eq_inv_pow]
  push_cast
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

lemma expectCube_add (n : ℕ) (F G : Cube n → ℝ) :
    expectCube n (fun ω => F ω + G ω) = expectCube n F + expectCube n G := by
  unfold expectCube
  rw [Finset.sum_add_distrib, mul_add]

lemma expectCube_sub (n : ℕ) (F G : Cube n → ℝ) :
    expectCube n (fun ω => F ω - G ω) = expectCube n F - expectCube n G := by
  unfold expectCube
  rw [Finset.sum_sub_distrib, mul_sub]

lemma expectCube_mul_const (n : ℕ) (c : ℝ) (F : Cube n → ℝ) :
    expectCube n (fun ω => c * F ω) = c * expectCube n F := by
  unfold expectCube
  rw [← Finset.mul_sum]
  ring

lemma expectCube_sum {ι : Type*} (s : Finset ι) (n : ℕ) (F : ι → Cube n → ℝ) :
    expectCube n (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, expectCube n (F i) := by
  unfold expectCube
  rw [Finset.sum_comm, Finset.mul_sum]

/-- Finset of all `2 ^ (n - l)` configurations in `Cube n` agreeing with `ω` on `i < l`. -/
def prefixExtensions {n : ℕ} (l : ℕ) (ω : Cube n) : Finset (Cube n) :=
  Finset.univ.filter (fun ω' : Cube n => ∀ i : Fin n, i.val < l → ω' i = ω i)

private def prefixDummies (n l : ℕ) : Finset (Cube n) :=
  Finset.univ.filter (fun σ : Cube n => ∀ i : Fin n, l ≤ i.val → σ i = false)

private lemma card_prefixDummies {n l : ℕ} (hl : l ≤ n) :
    (prefixDummies n l).card = 2 ^ l := by
  have hcard : Fintype.card (Cube l) = 2 ^ l := card_cube l
  rw [← hcard, ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun (u : Cube l) _ => fun i : Fin n => if h : i.val < l then u ⟨i.val, h⟩ else false)
    ?_ ?_ ?_
  · intro u _
    unfold prefixDummies
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
    have hnot : ¬ (i.val < l) := by omega
    simp [hnot]
  · intro u₁ _ u₂ _ heq
    funext j
    have hj_lt : j.val < n := lt_of_lt_of_le j.isLt hl
    have hval := congrFun heq ⟨j.val, hj_lt⟩
    simpa [j.isLt] using hval
  · intro σ hσ
    unfold prefixDummies at hσ
    rw [Finset.mem_filter] at hσ
    refine ⟨fun j : Fin l => σ ⟨j.val, lt_of_lt_of_le j.isLt hl⟩, Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i.val < l
    · simp [hi]
    · have hle : l ≤ i.val := by omega
      simp [hi, hσ.2 i hle]

/-- For `l ≤ n`, there are exactly `2 ^ (n - l)` extensions of the length-`l` prefix of `ω`. -/
theorem card_prefixExtensions {n l : ℕ} (hl : l ≤ n) (ω : Cube n) :
    (prefixExtensions l ω).card = 2 ^ (n - l) := by
  have hprod :
      ((prefixExtensions l ω) ×ˢ (prefixDummies n l)).card = (Finset.univ : Finset (Cube n)).card := by
    refine Finset.card_bij
      (fun p _ => fun i : Fin n => if i.val < l then p.2 i else p.1 i)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · rintro ⟨ω₁, σ₁⟩ hp₁ ⟨ω₂, σ₂⟩ hp₂ heq
      unfold prefixExtensions prefixDummies at hp₁ hp₂
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · by_cases hi : i.val < l
        · rw [hp₁.1.2 i hi, hp₂.1.2 i hi]
        · have h := congrFun heq i
          simpa [hi] using h
      · by_cases hi : i.val < l
        · have h := congrFun heq i
          simpa [hi] using h
        · have hle : l ≤ i.val := by omega
          rw [hp₁.2.2 i hle, hp₂.2.2 i hle]
    · intro τ _
      refine ⟨(patchCube l ω τ, fun i => if i.val < l then τ i else false), ?_, ?_⟩
      · unfold prefixExtensions prefixDummies
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, fun i hi => by simp [patchCube, hi]⟩,
          ⟨Finset.mem_univ _, fun i hi => ?_⟩⟩
        have hnot : ¬ (i.val < l) := by omega
        simp [hnot]
      · funext i
        by_cases hi : i.val < l <;> simp [patchCube, hi]
  rw [Finset.card_product, card_prefixDummies hl, Finset.card_univ, card_cube] at hprod
  have hpow : 2 ^ n = 2 ^ (n - l) * 2 ^ l := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hprod
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hprod

/-- Exact equivalence between `condExpCube` and averaging over the `2 ^ (n - l)` extensions of the
first `l` coordinates of `ω`. -/
theorem condExpCube_eq_filter_sum {n l : ℕ} (hl : l ≤ n) (F : Cube n → ℝ) (ω : Cube n) :
    condExpCube n F l ω =
      (2 : ℝ) ^ (-((n - l : ℕ) : ℤ)) * ∑ ω' ∈ prefixExtensions l ω, F ω' := by
  unfold condExpCube expectCube
  have hbij :
      (∑ τ : Cube n, F (patchCube l ω τ)) =
        ∑ p ∈ (prefixExtensions l ω) ×ˢ (prefixDummies n l), F p.1 := by
    symm
    refine Finset.sum_bij
      (fun p _ => fun i : Fin n => if i.val < l then p.2 i else p.1 i)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · rintro ⟨ω₁, σ₁⟩ hp₁ ⟨ω₂, σ₂⟩ hp₂ heq
      unfold prefixExtensions prefixDummies at hp₁ hp₂
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · by_cases hi : i.val < l
        · rw [hp₁.1.2 i hi, hp₂.1.2 i hi]
        · have h := congrFun heq i
          simpa [hi] using h
      · by_cases hi : i.val < l
        · have h := congrFun heq i
          simpa [hi] using h
        · have hle : l ≤ i.val := by omega
          rw [hp₁.2.2 i hle, hp₂.2.2 i hle]
    · intro τ _
      refine ⟨(patchCube l ω τ, fun i => if i.val < l then τ i else false), ?_, ?_⟩
      · unfold prefixExtensions prefixDummies
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, fun i hi => by simp [patchCube, hi]⟩,
          ⟨Finset.mem_univ _, fun i hi => ?_⟩⟩
        have hnot : ¬ (i.val < l) := by omega
        simp [hnot]
      · funext i
        by_cases hi : i.val < l <;> simp [patchCube, hi]
    · rintro ⟨ω', σ⟩ hp
      rw [Finset.mem_product, prefixExtensions, Finset.mem_filter] at hp
      have hpatch :
          patchCube l ω (fun i : Fin n => if i.val < l then σ i else ω' i) = ω' := by
        funext i
        by_cases hi : i.val < l
        · have hω' : ω' i = ω i := hp.1.2 i hi
          simp [patchCube, hi, hω']
        · simp [patchCube, hi]
      rw [hpatch]
  rw [hbij, Finset.sum_product]
  have hconst :
      (∑ ω' ∈ prefixExtensions l ω, ∑ _σ ∈ prefixDummies n l, F ω') =
        ((2 : ℝ) ^ l) * ∑ ω' ∈ prefixExtensions l ω, F ω' := by
    have hinner : ∀ ω' ∈ prefixExtensions l ω,
        (∑ _σ ∈ prefixDummies n l, F ω') = ((2 : ℝ) ^ l) * F ω' := by
      intro ω' _
      rw [Finset.sum_const, card_prefixDummies hl, nsmul_eq_mul]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hconst, ← mul_assoc]
  congr 1
  rw [two_zpow_neg_eq_inv_pow, two_zpow_neg_eq_inv_pow]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - l) * (2 : ℝ) ^ l := by
    rw [← pow_add]
    congr 1
    omega
  have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
  have h2nl : (2 : ℝ) ^ (n - l) ≠ 0 := by positivity
  rw [hpow]
  field_simp

@[simp] theorem condExpCube_zero (n : ℕ) (F : Cube n → ℝ) (ω : Cube n) :
    condExpCube n F 0 ω = expectCube n F := by
  unfold condExpCube
  have hpatch : ∀ τ : Cube n, patchCube 0 ω τ = τ := by
    intro τ
    funext i
    simp [patchCube]
  simp_rw [hpatch]

@[simp] theorem condExpCube_self (n : ℕ) (F : Cube n → ℝ) (ω : Cube n) :
    condExpCube n F n ω = F ω := by
  unfold condExpCube
  have hpatch : ∀ τ : Cube n, patchCube n ω τ = ω := by
    intro τ
    funext i
    simp [patchCube, i.isLt]
  simp_rw [hpatch]
  exact expectCube_const n (F ω)

theorem condExpCube_sub (n : ℕ) (F G : Cube n → ℝ) (l : ℕ) (ω : Cube n) :
    condExpCube n (fun x => F x - G x) l ω =
      condExpCube n F l ω - condExpCube n G l ω := by
  unfold condExpCube
  exact expectCube_sub n _ _

theorem condExpCube_congr_prefix {n l : ℕ} (F : Cube n → ℝ) {ω₁ ω₂ : Cube n}
    (h : ∀ i : Fin n, i.val < l → ω₁ i = ω₂ i) :
    condExpCube n F l ω₁ = condExpCube n F l ω₂ := by
  unfold condExpCube
  congr 1
  funext τ
  congr 1
  funext i
  by_cases hi : i.val < l
  · simp [patchCube, hi, h i hi]
  · simp [patchCube, hi]

/-- Linearity of one-letter influences: `D_l(F - G) = D_l(F) - D_l(G)`. -/
theorem influenceCube_sub (n : ℕ) (F G : Cube n → ℝ) (l : Fin n) (ω : Cube n) :
    influenceCube n (fun x => F x - G x) l ω =
      influenceCube n F l ω - influenceCube n G l ω := by
  unfold influenceCube
  rw [condExpCube_sub, condExpCube_sub]
  ring

private def flipBit {n : ℕ} (l : Fin n) (ω : Cube n) : Cube n :=
  Function.update ω l (!ω l)

private lemma flipBit_involutive {n : ℕ} (l : Fin n) :
    Function.Involutive (flipBit l) := by
  intro ω
  funext i
  by_cases hi : i = l
  · subst hi
    simp [flipBit]
  · simp [flipBit, hi]

private lemma sum_comp_flipBit {n : ℕ} (l : Fin n) (g : Cube n → ℝ) :
    (∑ ω : Cube n, g (flipBit l ω)) = ∑ ω : Cube n, g ω :=
  Fintype.sum_bijective (flipBit l) (flipBit_involutive l).bijective _ _ (fun _ => rfl)

private lemma expectCube_comp_flipBit {n : ℕ} (l : Fin n) (g : Cube n → ℝ) :
    expectCube n (fun ω => g (flipBit l ω)) = expectCube n g := by
  unfold expectCube
  rw [sum_comp_flipBit]

private lemma patchCube_succ_update {n : ℕ} (l : Fin n) (ω τ : Cube n) (b : Bool) :
    patchCube (l.val + 1) (Function.update ω l b) τ =
      patchCube l.val ω (Function.update τ l b) := by
  funext i
  by_cases hil : i.val < l.val
  · have hne : i ≠ l := fun h => by subst h; omega
    have hil1 : i.val < l.val + 1 := by omega
    simp [patchCube, hil, hil1, hne]
  · by_cases heq : i = l
    · subst heq
      have hlt1 : i.val < i.val + 1 := Nat.lt_succ_self _
      simp [patchCube, hlt1]
    · have hne_val : i.val ≠ l.val := fun h => heq (Fin.ext h)
      have hnot1 : ¬ (i.val < l.val + 1) := by omega
      simp [patchCube, hil, hnot1, heq]

/-- **One-Step Fair Binary Martingale Identity (`W1951` §4 line 166):**
`𝔼[F | ℱ_l](ω)` is the exact midpoint of the two next-letter conditionals
`𝔼[F | ℱ_{l + 1}](ω[l := true])` and `𝔼[F | ℱ_{l + 1}](ω[l := false])`. -/
theorem condExpCube_martingale_step (n : ℕ) (F : Cube n → ℝ) (l : Fin n) (ω : Cube n) :
    (condExpCube n F (l.val + 1) (Function.update ω l true) +
        condExpCube n F (l.val + 1) (Function.update ω l false)) / 2 =
      condExpCube n F l.val ω := by
  unfold condExpCube expectCube
  simp_rw [patchCube_succ_update]
  let g : Cube n → ℝ := fun τ => F (patchCube l.val ω τ)
  have hpoint : ∀ τ : Cube n,
      g (Function.update τ l true) + g (Function.update τ l false) =
        g τ + g (flipBit l τ) := by
    intro τ
    cases hb : τ l
    · have hfalse : Function.update τ l false = τ := by
        funext i
        by_cases hi : i = l
        · subst hi; simp [hb]
        · simp [hi]
      have htrue : Function.update τ l true = flipBit l τ := by
        funext i
        by_cases hi : i = l
        · subst hi; simp [flipBit, hb]
        · simp [flipBit, hi]
      rw [htrue, hfalse, add_comm]
    · have htrue : Function.update τ l true = τ := by
        funext i
        by_cases hi : i = l
        · subst hi; simp [hb]
        · simp [hi]
      have hfalse : Function.update τ l false = flipBit l τ := by
        funext i
        by_cases hi : i = l
        · subst hi; simp [flipBit, hb]
        · simp [flipBit, hi]
      rw [htrue, hfalse]
  have hsum :
      (∑ τ : Cube n, g (Function.update τ l true)) +
          (∑ τ : Cube n, g (Function.update τ l false)) =
        2 * ∑ τ : Cube n, g τ := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, sum_comp_flipBit l g]
    ring
  change ((2 : ℝ) ^ (-(n : ℤ)) * (∑ τ : Cube n, g (Function.update τ l true)) +
      (2 : ℝ) ^ (-(n : ℤ)) * (∑ τ : Cube n, g (Function.update τ l false))) / 2 =
    (2 : ℝ) ^ (-(n : ℤ)) * ∑ τ : Cube n, g τ
  calc
    ((2 : ℝ) ^ (-(n : ℤ)) * (∑ τ : Cube n, g (Function.update τ l true)) +
        (2 : ℝ) ^ (-(n : ℤ)) * (∑ τ : Cube n, g (Function.update τ l false))) / 2
      = (2 : ℝ) ^ (-(n : ℤ)) *
          (((∑ τ : Cube n, g (Function.update τ l true)) +
              (∑ τ : Cube n, g (Function.update τ l false))) / 2) := by ring
    _ = (2 : ℝ) ^ (-(n : ℤ)) * ((2 * ∑ τ : Cube n, g τ) / 2) := by rw [hsum]
    _ = (2 : ℝ) ^ (-(n : ℤ)) * ∑ τ : Cube n, g τ := by ring

/-- **`W1951` §4 Line 166 Martingale Increment Formula:**
*"Each increment is the next departure sign (one for odd and minus one for even) times its
half-difference."* -/
theorem martingale_increment_eq_sign_mul_influence
    (n : ℕ) (F : Cube n → ℝ) (l : Fin n) (ω : Cube n) :
    condExpCube n F (l.val + 1) ω - condExpCube n F l.val ω =
      (if ω l then (1 : ℝ) else -1) * influenceCube n F l ω := by
  cases hb : ω l
  · have hupd : Function.update ω l false = ω := by
      funext i
      by_cases hi : i = l
      · subst hi; simp [hb]
      · simp [hi]
    have hval : condExpCube n F (l.val + 1) ω =
        condExpCube n F (l.val + 1) (Function.update ω l false) := by
      rw [hupd]
    rw [hval, ← condExpCube_martingale_step n F l ω]
    unfold influenceCube
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · have hupd : Function.update ω l true = ω := by
      funext i
      by_cases hi : i = l
      · subst hi; simp [hb]
      · simp [hi]
    have hval : condExpCube n F (l.val + 1) ω =
        condExpCube n F (l.val + 1) (Function.update ω l true) := by
      rw [hupd]
    rw [hval, ← condExpCube_martingale_step n F l ω]
    unfold influenceCube
    simp only [↓reduceIte]
    ring

/-- Pointwise square of the martingale increment equals the square of the one-letter influence. -/
theorem martingale_increment_sq_eq_influence_sq
    (n : ℕ) (F : Cube n → ℝ) (l : Fin n) (ω : Cube n) :
    (condExpCube n F (l.val + 1) ω - condExpCube n F l.val ω) ^ 2 =
      (influenceCube n F l ω) ^ 2 := by
  rw [martingale_increment_eq_sign_mul_influence]
  cases ω l <;> simp

private lemma influenceCube_flipBit (n : ℕ) (F : Cube n → ℝ) (l : Fin n) (ω : Cube n) :
    influenceCube n F l (flipBit l ω) = influenceCube n F l ω := by
  unfold influenceCube flipBit
  simp only [Function.update_idem]

private lemma condExpCube_flipBit_self (n : ℕ) (F : Cube n → ℝ) (l : Fin n) (ω : Cube n) :
    condExpCube n F l.val (flipBit l ω) = condExpCube n F l.val ω := by
  refine condExpCube_congr_prefix F fun i hi => ?_
  have hne : i ≠ l := fun h => by subst h; omega
  simp [flipBit, hne]

/-- Orthogonality of martingale increment against current conditional expectation:
`𝔼[M_l * (M_{l + 1} - M_l)] = 0`. -/
theorem expectCube_condExp_mul_increment_eq_zero
    (n : ℕ) (F : Cube n → ℝ) (l : Fin n) :
    expectCube n
        (fun ω =>
          condExpCube n F l.val ω *
            (condExpCube n F (l.val + 1) ω - condExpCube n F l.val ω)) = 0 := by
  let g : Cube n → ℝ := fun ω =>
    condExpCube n F l.val ω * (condExpCube n F (l.val + 1) ω - condExpCube n F l.val ω)
  have hanti : ∀ ω : Cube n, g (flipBit l ω) = -g ω := by
    intro ω
    dsimp only [g]
    rw [martingale_increment_eq_sign_mul_influence n F l (flipBit l ω),
      martingale_increment_eq_sign_mul_influence n F l ω,
      condExpCube_flipBit_self, influenceCube_flipBit]
    have hfl : flipBit l ω l = !ω l := by simp [flipBit]
    rw [hfl]
    cases ω l <;> simp
  have hinv := expectCube_comp_flipBit l g
  simp_rw [hanti] at hinv
  have hneg : expectCube n (fun ω => -g ω) = -expectCube n g := by
    simpa using expectCube_mul_const n (-1) g
  rw [hneg] at hinv
  change expectCube n g = 0
  linarith

private lemma expectCube_condExp_succ_sq (n : ℕ) (F : Cube n → ℝ) (l : Fin n) :
    expectCube n (fun ω => (condExpCube n F (l.val + 1) ω) ^ 2) =
      expectCube n (fun ω => (condExpCube n F l.val ω) ^ 2) +
        expectCube n (fun ω => (influenceCube n F l ω) ^ 2) := by
  have horth := expectCube_condExp_mul_increment_eq_zero n F l
  have hdecomp : ∀ ω : Cube n,
      (condExpCube n F (l.val + 1) ω) ^ 2 =
        (condExpCube n F l.val ω) ^ 2 +
          2 * (condExpCube n F l.val ω *
                (condExpCube n F (l.val + 1) ω - condExpCube n F l.val ω)) +
          (influenceCube n F l ω) ^ 2 := by
    intro ω
    rw [← martingale_increment_sq_eq_influence_sq n F l ω]
    ring
  simp_rw [hdecomp]
  rw [expectCube_add, expectCube_add, expectCube_mul_const, horth, mul_zero, add_zero]

/-- **Single-Function Martingale Influence Parseval Identity (`W1951` §4 line 166):**
For every `F : Cube n → ℝ`,
`𝔼[∑_{l < n} D_l(F)²] + (𝔼[F])² = 𝔼[F²]`. -/
theorem martingale_influence_parseval (n : ℕ) (F : Cube n → ℝ) :
    expectCube n (fun ω => ∑ l : Fin n, (influenceCube n F l ω) ^ 2) +
        (expectCube n F) ^ 2 =
      expectCube n (fun ω => (F ω) ^ 2) := by
  rw [expectCube_sum]
  have htelescope : ∀ k : ℕ, (hk : k ≤ n) →
      (∑ j ∈ Finset.range k,
          if h : j < n then expectCube n (fun ω => (influenceCube n F ⟨j, h⟩ ω) ^ 2) else 0) +
        (expectCube n F) ^ 2 =
      expectCube n (fun ω => (condExpCube n F k ω) ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, condExpCube_zero, expectCube_const]
    | succ k ih =>
      intro hk
      have hk_lt : k < n := by omega
      rw [Finset.sum_range_succ, dif_pos hk_lt]
      have hstep := expectCube_condExp_succ_sq n F ⟨k, hk_lt⟩
      have hprev := ih (by omega)
      linarith
  have hn := htelescope n le_rfl
  simp only [condExpCube_self] at hn
  rw [Finset.sum_fin_eq_sum_range]
  exact hn

/-- **`W1951` §4 Line 166 Two-Function Martingale Influence Parseval Identity:**
For any two cube functionals `F, G : Cube n → ℝ`,
`𝔼[∑_{l < n} (D_l(F) - D_l(G))²] + (𝔼[F] - 𝔼[G])² = 𝔼[(F - G)²]`. -/
theorem martingale_influence_diff_parseval (n : ℕ) (F G : Cube n → ℝ) :
    expectCube n
          (fun ω => ∑ l : Fin n, (influenceCube n F l ω - influenceCube n G l ω) ^ 2) +
        (expectCube n F - expectCube n G) ^ 2 =
      expectCube n (fun ω => (F ω - G ω) ^ 2) := by
  have h := martingale_influence_parseval n (fun ω => F ω - G ω)
  simp_rw [influenceCube_sub, expectCube_sub] at h
  exact h

/-- **`W1951` §4 Eq. (2) Line 166 Influence Mean-Square Inequality:**
The expected sum of squared one-letter influence differences is bounded above by the terminal
mean-square error `𝔼[(F - G)²]`. -/
theorem martingale_influence_diff_sq_le (n : ℕ) (F G : Cube n → ℝ) :
    expectCube n
        (fun ω => ∑ l : Fin n, (influenceCube n F l ω - influenceCube n G l ω) ^ 2) ≤
      expectCube n (fun ω => (F ω - G ω) ^ 2) := by
  have h := martingale_influence_diff_parseval n F G
  have hsq : 0 ≤ (expectCube n F - expectCube n G) ^ 2 := sq_nonneg _
  linarith

/-! ## §4. Ordered `{0, 1}^r` Vector Total-Variation Bound (`W1951` §4 Eq. (1)) -/

/-- Monotone (non-decreasing) Boolean vector predicate on `Fin r → Bool` (`W1951` §4 line 168). -/
def IsOrderedVec {r : ℕ} (v : Fin r → Bool) : Prop :=
  ∀ i j : Fin r, i ≤ j → v i = true → v j = true

/-- Decidable Boolean predicate for `IsOrderedVec`. -/
def isOrderedVecBool {r : ℕ} (v : Fin r → Bool) : Bool :=
  decide (∀ i : Fin r, ∀ j : Fin r, i ≤ j → v i = true → v j = true)

/-- Canonical `k`-step ordered vector on `Fin r` (`0 ≤ k ≤ r`), with `r - k` leading `false`s
followed by `k` trailing `true`s. -/
def stepVec (r k : ℕ) : Fin r → Bool :=
  fun i => decide (r - k ≤ i.val)

/-- Coordinate-`i` marginal probability of a distribution `μ` on `Fin r → Bool`. -/
def marginal {r : ℕ} (μ : (Fin r → Bool) → ℝ) (i : Fin r) : ℝ :=
  ∑ v : Fin r → Bool, if v i then μ v else 0

/-- Total mass of `μ` placed off the `r + 1` ordered vectors (`W1951` §4 line 169). -/
def offOrderProb {r : ℕ} (μ : (Fin r → Bool) → ℝ) : ℝ :=
  ∑ v : Fin r → Bool, if isOrderedVecBool v then 0 else μ v

/-- Total variation distance `(1 / 2) * ∑_v |μ(v) - ν(v)|` on `Fin r → Bool` (`W1951` Eq. (1)). -/
noncomputable def tvDist {r : ℕ} (μ ν : (Fin r → Bool) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : Fin r → Bool, |μ v - ν v|

@[simp] lemma isOrderedVecBool_eq_true_iff {r : ℕ} (v : Fin r → Bool) :
    isOrderedVecBool v = true ↔ IsOrderedVec v := by
  simp [isOrderedVecBool, IsOrderedVec]

lemma isOrderedVec_stepVec (r k : ℕ) : IsOrderedVec (stepVec r k) := by
  intro i j hij hvi
  simp only [stepVec, decide_eq_true_eq] at hvi ⊢
  have hij_val : i.val ≤ j.val := hij
  exact le_trans hvi hij_val

private def trueCount {r : ℕ} (v : Fin r → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => v i = true)).card

private lemma trueCount_le (r : ℕ) (v : Fin r → Bool) : trueCount v ≤ r := by
  unfold trueCount
  calc
    (Finset.univ.filter (fun i : Fin r => v i = true)).card
      ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
    _ = r := by simp

private lemma trueCount_stepVec {r k : ℕ} (hk : k ≤ r) :
    trueCount (stepVec r k) = k := by
  unfold trueCount
  rw [← Finset.card_range k]
  symm
  refine Finset.card_bij
    (fun j (hj : j ∈ Finset.range k) =>
      (⟨r - k + j, by rw [Finset.mem_range] at hj; omega⟩ : Fin r))
    ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp [stepVec]
  · intro j₁ hj₁ j₂ hj₂ heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega
  · intro i hi
    rw [Finset.mem_filter] at hi
    have hle : r - k ≤ i.val := by simpa [stepVec] using hi.2
    refine ⟨i.val - (r - k), ?_, ?_⟩
    · rw [Finset.mem_range]
      have hilt : i.val < r := i.isLt
      omega
    · apply Fin.ext
      dsimp only
      omega

private lemma eq_stepVec_trueCount_of_isOrderedVec {r : ℕ} {v : Fin r → Bool}
    (hv : IsOrderedVec v) : v = stepVec r (trueCount v) := by
  let S : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => v i = true)
  by_cases hS : S.Nonempty
  · let m : Fin r := S.min' hS
    have hm_mem : m ∈ S := S.min'_mem hS
    have hvm : v m = true := (Finset.mem_filter.mp hm_mem).2
    have hv_eq : v = stepVec r (r - m.val) := by
      funext i
      have hm_lt : m.val < r := m.isLt
      have hsub : r - (r - m.val) = m.val := by omega
      simp only [stepVec, hsub]
      by_cases hmi : m ≤ i
      · have hvi : v i = true := hv m i hmi hvm
        have hmi_val : m.val ≤ i.val := hmi
        simp [hvi, hmi_val]
      · have hnot_mem : i ∉ S := fun hiS => hmi (S.min'_le i hiS)
        have hvi_ne : ¬ (v i = true) := fun h => hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hvi_false : v i = false := Bool.eq_false_iff.mpr hvi_ne
        have hnot_val : ¬ (m.val ≤ i.val) := hmi
        simp [hvi_false, hnot_val]
    have htc : trueCount v = r - m.val := by
      rw [hv_eq]
      exact trueCount_stepVec (Nat.sub_le r m.val)
    rwa [htc]
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    have htc : trueCount v = 0 := by
      change S.card = 0
      rw [hempty, Finset.card_empty]
    rw [htc]
    funext i
    have hnot_mem : i ∉ S := by simp [hempty]
    have hvi_ne : ¬ (v i = true) :=
      fun h => hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hvi_false : v i = false := Bool.eq_false_iff.mpr hvi_ne
    have hstep_false : stepVec r 0 i = false := by
      simp only [stepVec, Nat.sub_zero, decide_eq_false_iff_not]
      exact not_le.mpr i.isLt
    rw [hvi_false, hstep_false]

/-- **Exact Characterization of Ordered Vectors (`W1951` §4 line 170):**
A vector `v : Fin r → Bool` is ordered (`IsOrderedVec v`) iff there exists a unique `k ≤ r`
such that `v = stepVec r k`. -/
theorem isOrderedVec_iff_existsUnique_stepVec {r : ℕ} (v : Fin r → Bool) :
    IsOrderedVec v ↔ ∃! k : ℕ, k ≤ r ∧ v = stepVec r k := by
  constructor
  · intro hv
    refine ⟨trueCount v, ⟨trueCount_le r v, eq_stepVec_trueCount_of_isOrderedVec hv⟩, ?_⟩
    rintro k ⟨hk, rfl⟩
    exact (trueCount_stepVec hk).symm
  · rintro ⟨k, ⟨_, rfl⟩, _⟩
    exact isOrderedVec_stepVec r k

private def orderedFinset (r : ℕ) : Finset (Fin r → Bool) :=
  Finset.univ.filter (fun v : Fin r → Bool => isOrderedVecBool v = true)

private lemma orderedFinset_eq_image (r : ℕ) :
    orderedFinset r = (Finset.range (r + 1)).image (stepVec r) := by
  ext v
  simp only [orderedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    isOrderedVecBool_eq_true_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hv
    exact ⟨trueCount v, Nat.lt_succ_of_le (trueCount_le r v),
      (eq_stepVec_trueCount_of_isOrderedVec hv).symm⟩
  · rintro ⟨k, _, rfl⟩
    exact isOrderedVec_stepVec r k

private lemma stepVec_injOn_range (r : ℕ) :
    Set.InjOn (stepVec r) ↑(Finset.range (r + 1)) := by
  intro k₁ hk₁ k₂ hk₂ heq
  simp only [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
  have h1 := trueCount_stepVec (r := r) (k := k₁) (by omega)
  have h2 := trueCount_stepVec (r := r) (k := k₂) (by omega)
  rw [heq] at h1
  omega

/-- There are exactly `r + 1` ordered Boolean vectors in `Fin r → Bool`. -/
theorem card_orderedVec (r : ℕ) :
    (Finset.univ.filter (fun v : Fin r → Bool => isOrderedVecBool v)).card = r + 1 := by
  change (orderedFinset r).card = r + 1
  rw [orderedFinset_eq_image, Finset.card_image_of_injOn (stepVec_injOn_range r),
    Finset.card_range]

private lemma sum_orderedFinset_eq_sum_range (r : ℕ) (f : (Fin r → Bool) → ℝ) :
    (∑ v ∈ orderedFinset r, f v) = ∑ k ∈ Finset.range (r + 1), f (stepVec r k) := by
  rw [orderedFinset_eq_image, Finset.sum_image (stepVec_injOn_range r)]

private def orderedTail {r : ℕ} (μ : (Fin r → Bool) → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (r + 1)).filter (fun k => j ≤ k), μ (stepVec r k)

private lemma orderedTail_succ_self {r : ℕ} (μ : (Fin r → Bool) → ℝ) :
    orderedTail μ (r + 1) = 0 := by
  unfold orderedTail
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hk
  omega

private lemma orderedTail_sub_succ {r j : ℕ} (μ : (Fin r → Bool) → ℝ) (hj : j ≤ r) :
    orderedTail μ j - orderedTail μ (j + 1) = μ (stepVec r j) := by
  unfold orderedTail
  have hset :
      (Finset.range (r + 1)).filter (fun k => j ≤ k) =
        insert j ((Finset.range (r + 1)).filter (fun k => j + 1 ≤ k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  have hnot_mem : j ∉ (Finset.range (r + 1)).filter (fun k => j + 1 ≤ k) := by
    simp
  rw [hset, Finset.sum_insert hnot_mem]
  ring

private lemma orderedTail_zero_add_offOrder {r : ℕ} (μ : (Fin r → Bool) → ℝ) :
    orderedTail μ 0 + offOrderProb μ = ∑ v : Fin r → Bool, μ v := by
  have h0 : orderedTail μ 0 = ∑ v ∈ orderedFinset r, μ v := by
    unfold orderedTail
    rw [sum_orderedFinset_eq_sum_range]
    have hfilt : (Finset.range (r + 1)).filter (fun k => 0 ≤ k) = Finset.range (r + 1) := by
      ext k
      simp
    rw [hfilt]
  have hoff :
      offOrderProb μ =
        ∑ v ∈ Finset.univ.filter (fun v : Fin r → Bool => ¬ (isOrderedVecBool v = true)), μ v := by
    unfold offOrderProb
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases isOrderedVecBool v <;> simp
  rw [h0, hoff]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : Fin r → Bool => isOrderedVecBool v = true) μ

private def offMarginal {r : ℕ} (μ : (Fin r → Bool) → ℝ) (i : Fin r) : ℝ :=
  ∑ v : Fin r → Bool, if isOrderedVecBool v then 0 else if v i then μ v else 0

private lemma offMarginal_bounds {r : ℕ} {μ : (Fin r → Bool) → ℝ} (hμ : ∀ v, 0 ≤ μ v)
    (i : Fin r) :
    0 ≤ offMarginal μ i ∧ offMarginal μ i ≤ offOrderProb μ := by
  constructor
  · unfold offMarginal
    refine Finset.sum_nonneg fun v _ => ?_
    have := hμ v
    cases isOrderedVecBool v <;> cases v i <;> simp [this]
  · unfold offMarginal offOrderProb
    refine Finset.sum_le_sum fun v _ => ?_
    have := hμ v
    cases isOrderedVecBool v <;> cases v i <;> simp [this]

private lemma offOrderProb_nonneg {r : ℕ} {μ : (Fin r → Bool) → ℝ} (hμ : ∀ v, 0 ≤ μ v) :
    0 ≤ offOrderProb μ := by
  unfold offOrderProb
  refine Finset.sum_nonneg fun v _ => ?_
  have := hμ v
  cases isOrderedVecBool v <;> simp [this]

private lemma marginal_eq_orderedTail_add_offMarginal {r : ℕ} (μ : (Fin r → Bool) → ℝ)
    (i : Fin r) :
    marginal μ i = orderedTail μ (r - i.val) + offMarginal μ i := by
  have hsplit :
      marginal μ i =
        (∑ v ∈ orderedFinset r, if v i then μ v else 0) + offMarginal μ i := by
    unfold marginal offMarginal orderedFinset
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases isOrderedVecBool v <;> cases v i <;> simp
  rw [hsplit]
  congr 1
  rw [sum_orderedFinset_eq_sum_range]
  unfold orderedTail
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hi_lt : i.val < r := i.isLt
  have hiff : (stepVec r k i = true) ↔ (r - i.val ≤ k) := by
    simp only [stepVec, decide_eq_true_eq]
    omega
  by_cases hcond : r - i.val ≤ k
  · have ht : stepVec r k i = true := hiff.mpr hcond
    simp [ht, hcond]
  · have hf : stepVec r k i = false := Bool.eq_false_iff.mpr (mt hiff.mp hcond)
    simp [hf, hcond]

private lemma sum_abs_sub_succ_le (A : ℕ → ℝ) :
    ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), |A k - A (k + 1)|) ≤
        |A 0| + |A (m + 1)| + 2 * ∑ k ∈ Finset.Icc 1 m, |A k| := by
  intro m
  induction m with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    have hempty : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by decide
    rw [hempty, Finset.sum_empty, mul_zero, add_zero]
    exact abs_sub _ _
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 1)]
    have hstep : |A (m + 1) - A (m + 2)| ≤ |A (m + 1)| + |A (m + 2)| := abs_sub _ _
    have hicc :
        (Finset.Icc 1 (m + 1)) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (m + 1) ∉ Finset.Icc 1 m := by simp
    rw [hicc, Finset.sum_insert hnot]
    linarith

/-- **`W1951` §4 Eq. (1) Lines 170–171 Ordered-Vector Total-Variation Reduction:**
For any two probability distributions `μ, ν` on `Fin r → Bool`, the total variation distance
`tvDist μ ν` is bounded by the sum of single-coordinate marginal errors plus `(r + 1)` times the
off-order masses `offOrderProb μ + offOrderProb ν`. -/
theorem tvDist_le_sum_marginal_add_offOrder {r : ℕ}
    {μ ν : (Fin r → Bool) → ℝ}
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hν_nonneg : ∀ v, 0 ≤ ν v) (hν_sum : ∑ v, ν v = 1) :
    tvDist μ ν ≤
      (∑ i : Fin r, |marginal μ i - marginal ν i|) +
        ((r : ℝ) + 1) * (offOrderProb μ + offOrderProb ν) := by
  let offSum : ℝ := offOrderProb μ + offOrderProb ν
  have hoffμ_nn : 0 ≤ offOrderProb μ := offOrderProb_nonneg hμ_nonneg
  have hoffν_nn : 0 ≤ offOrderProb ν := offOrderProb_nonneg hν_nonneg
  have hsplit_L1 :
      (∑ v : Fin r → Bool, |μ v - ν v|) =
        (∑ v ∈ orderedFinset r, |μ v - ν v|) +
          ∑ v ∈ Finset.univ.filter (fun v : Fin r → Bool => ¬ (isOrderedVecBool v = true)),
            |μ v - ν v| :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Fin r → Bool => isOrderedVecBool v = true)
      (fun v => |μ v - ν v|)).symm
  have hoff_L1 :
      (∑ v ∈ Finset.univ.filter (fun v : Fin r → Bool => ¬ (isOrderedVecBool v = true)),
          |μ v - ν v|) ≤ offSum := by
    have hpt :
        (∑ v ∈ Finset.univ.filter (fun v : Fin r → Bool => ¬ (isOrderedVecBool v = true)),
            |μ v - ν v|) ≤
          ∑ v ∈ Finset.univ.filter (fun v : Fin r → Bool => ¬ (isOrderedVecBool v = true)),
            (μ v + ν v) := by
      refine Finset.sum_le_sum fun v _ => ?_
      calc
        |μ v - ν v| ≤ |μ v| + |ν v| := abs_sub _ _
        _ = μ v + ν v := by rw [abs_of_nonneg (hμ_nonneg v), abs_of_nonneg (hν_nonneg v)]
    have heq :
        (∑ v ∈ Finset.univ.filter (fun v : Fin r → Bool => ¬ (isOrderedVecBool v = true)),
            (μ v + ν v)) = offSum := by
      dsimp only [offSum]
      unfold offOrderProb
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      cases isOrderedVecBool v <;> simp
    linarith
  let A : ℕ → ℝ := fun j => orderedTail μ j - orderedTail ν j
  have hord_eq :
      (∑ v ∈ orderedFinset r, |μ v - ν v|) =
        ∑ k ∈ Finset.range (r + 1), |A k - A (k + 1)| := by
    rw [sum_orderedFinset_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hμk := orderedTail_sub_succ μ (j := k) (by omega)
    have hνk := orderedTail_sub_succ ν (j := k) (by omega)
    dsimp only [A]
    have hsub : μ (stepVec r k) - ν (stepVec r k) =
        (orderedTail μ k - orderedTail ν k) - (orderedTail μ (k + 1) - orderedTail ν (k + 1)) := by
      linarith
    rw [hsub]
  have hAr1 : A (r + 1) = 0 := by
    dsimp only [A]
    rw [orderedTail_succ_self, orderedTail_succ_self, sub_self]
  have hA0_le : |A 0| ≤ offSum := by
    have h0μ := orderedTail_zero_add_offOrder μ
    have h0ν := orderedTail_zero_add_offOrder ν
    rw [hμ_sum] at h0μ
    rw [hν_sum] at h0ν
    have hA0_eq : A 0 = offOrderProb ν - offOrderProb μ := by
      dsimp only [A]
      linarith
    rw [hA0_eq]
    calc
      |offOrderProb ν - offOrderProb μ| ≤ |offOrderProb ν| + |offOrderProb μ| := abs_sub _ _
      _ = offSum := by
        dsimp only [offSum]
        rw [abs_of_nonneg hoffν_nn, abs_of_nonneg hoffμ_nn, add_comm]
  have hIcc_eq_fin :
      (∑ j ∈ Finset.Icc 1 r, |A j|) = ∑ i : Fin r, |A (r - i.val)| := by
    symm
    refine Finset.sum_bij
      (fun (i : Fin r) _ => r - i.val)
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _
      rw [Finset.mem_Icc]
      have := i.isLt
      omega
    · intro i₁ _ i₂ _ heq
      have h1 := i₁.isLt
      have h2 := i₂.isLt
      exact Fin.ext (by omega)
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨⟨r - j, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only
      omega
  have hfin_le :
      (∑ i : Fin r, |A (r - i.val)|) ≤
        (∑ i : Fin r, |marginal μ i - marginal ν i|) + (r : ℝ) * offSum := by
    have hpt : ∀ i : Fin r,
        |A (r - i.val)| ≤ |marginal μ i - marginal ν i| + offSum := by
      intro i
      have hmμ := marginal_eq_orderedTail_add_offMarginal μ i
      have hmν := marginal_eq_orderedTail_add_offMarginal ν i
      obtain ⟨heμ0, heμ1⟩ := offMarginal_bounds hμ_nonneg i
      obtain ⟨heν0, heν1⟩ := offMarginal_bounds hν_nonneg i
      have hAi : A (r - i.val) =
          (marginal μ i - marginal ν i) - (offMarginal μ i - offMarginal ν i) := by
        dsimp only [A]
        linarith
      rw [hAi]
      have herr : |offMarginal μ i - offMarginal ν i| ≤ offSum := by
        dsimp only [offSum]
        rw [abs_le]
        constructor <;> linarith
      calc
        |(marginal μ i - marginal ν i) - (offMarginal μ i - offMarginal ν i)|
          ≤ |marginal μ i - marginal ν i| + |offMarginal μ i - offMarginal ν i| := abs_sub _ _
        _ ≤ |marginal μ i - marginal ν i| + offSum := by linarith
    calc
      (∑ i : Fin r, |A (r - i.val)|)
        ≤ ∑ i : Fin r, (|marginal μ i - marginal ν i| + offSum) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = (∑ i : Fin r, |marginal μ i - marginal ν i|) + (r : ℝ) * offSum := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have htele := sum_abs_sub_succ_le A r
  rw [hAr1, abs_zero, add_zero, hIcc_eq_fin] at htele
  unfold tvDist
  rw [hsplit_L1, hord_eq]
  dsimp only [offSum] at hoff_L1 hA0_le hfin_le
  linarith

/-- **`W1951` §4 Line 169 Common-Threshold Adjacent Decrease Identity:**
If two Boolean random variables `(X₁, X₂) = (decide (t₁ < Z), decide (t₂ < Z))` are driven by
a **single shared** scalar random variable `Z` (in any linear order `α`, e.g. `ℤ` or `ℝ`, under any
nonnegative probability weights `w : Ω → ℝ`), then the probability of a decrease `(true, false)`
equals `max 0 (Pr(X₁ = true) - Pr(X₂ = true))` — even when the thresholds `t₁` and `t₂` cross. -/
theorem common_threshold_adjacent_decrease
    {Ω α : Type*} [Fintype Ω] [LinearOrder α]
    (w : Ω → ℝ) (hw : ∀ ω : Ω, 0 ≤ w ω) (Z : Ω → α) (t₁ t₂ : α) :
    (∑ ω : Ω, if decide (t₁ < Z ω) = true ∧ decide (t₂ < Z ω) = false then w ω else 0) =
      max 0
        ((∑ ω : Ω, if decide (t₁ < Z ω) = true then w ω else 0) -
          (∑ ω : Ω, if decide (t₂ < Z ω) = true then w ω else 0)) := by
  rcases le_or_gt t₂ t₁ with hle | hlt
  · have hzero :
        (∑ ω : Ω, if decide (t₁ < Z ω) = true ∧ decide (t₂ < Z ω) = false then w ω else 0) = 0 := by
      refine Finset.sum_eq_zero fun ω _ => ?_
      have hnot : ¬ (decide (t₁ < Z ω) = true ∧ decide (t₂ < Z ω) = false) := by
        simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
        rintro ⟨h1, h2⟩
        exact not_lt_of_ge (le_trans h2 hle) h1
      rw [if_neg hnot]
    have hsub_le :
        (∑ ω : Ω, if decide (t₁ < Z ω) = true then w ω else 0) -
          (∑ ω : Ω, if decide (t₂ < Z ω) = true then w ω else 0) ≤ 0 := by
      have hsum_le :
          (∑ ω : Ω, if decide (t₁ < Z ω) = true then w ω else 0) ≤
            ∑ ω : Ω, if decide (t₂ < Z ω) = true then w ω else 0 := by
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases h1 : t₁ < Z ω
        · have h2 : t₂ < Z ω := lt_of_le_of_lt hle h1
          simp [h1, h2]
        · simp only [decide_eq_true_eq, h1, ↓reduceIte]
          split_ifs
          · exact hw ω
          · exact le_rfl
      linarith
    rw [hzero, max_eq_left hsub_le]
  · have hdiff :
        (∑ ω : Ω, if decide (t₁ < Z ω) = true ∧ decide (t₂ < Z ω) = false then w ω else 0) =
          (∑ ω : Ω, if decide (t₁ < Z ω) = true then w ω else 0) -
            (∑ ω : Ω, if decide (t₂ < Z ω) = true then w ω else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h2 : t₂ < Z ω
      · have h1 : t₁ < Z ω := lt_trans hlt h2
        simp [h1, h2]
      · by_cases h1 : t₁ < Z ω <;> simp [h1, h2]
    have hnonneg :
        0 ≤ ∑ ω : Ω, if decide (t₁ < Z ω) = true ∧ decide (t₂ < Z ω) = false then w ω else 0 := by
      refine Finset.sum_nonneg fun ω _ => ?_
      split_ifs
      · exact hw ω
      · exact le_rfl
    rw [hdiff] at hnonneg ⊢
    exact (max_eq_right hnonneg).symm

/-- **Adjacent-Decrease Union Bound for `offOrderProb` (`W1951` §4 line 169):**
Every off-order Boolean vector has at least one adjacent decrease `(v k = true ∧ v (k + 1) = false)`,
so `offOrderProb μ` is bounded by the sum of the `r - 1` adjacent-decrease probabilities. -/
theorem offOrderProb_le_sum_adjacent_decrease {r : ℕ}
    {μ : (Fin r → Bool) → ℝ} (hμ : ∀ v, 0 ≤ μ v) :
    offOrderProb μ ≤
      ∑ k : Fin (r - 1),
        ∑ v : Fin r → Bool,
          if v ⟨k.val, by omega⟩ = true ∧ v ⟨k.val + 1, by omega⟩ = false then μ v else 0 := by
  rw [Finset.sum_comm]
  unfold offOrderProb
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hord : isOrderedVecBool v = true
  · rw [if_pos hord]
    refine Finset.sum_nonneg fun k _ => ?_
    split_ifs
    · exact hμ v
    · exact le_rfl
  · rw [if_neg hord]
    have hnot_ord : ¬ IsOrderedVec v := mt (isOrderedVecBool_eq_true_iff v).mpr hord
    have hex_adj :
        ∃ k : Fin (r - 1),
          v ⟨k.val, by omega⟩ = true ∧ v ⟨k.val + 1, by omega⟩ = false := by
      by_contra hno_adj
      refine hnot_ord ?_
      intro i j hij hvi
      have hstep : ∀ d : ℕ, (hd : i.val + d < r) → v ⟨i.val + d, hd⟩ = true := by
        intro d
        induction d with
        | zero =>
          intro hd
          have heq : (⟨i.val + 0, hd⟩ : Fin r) = i := Fin.ext (Nat.add_zero _)
          rwa [heq]
        | succ d ih =>
          intro hd
          have hd0 : i.val + d < r := by omega
          have hprev := ih hd0
          let k : Fin (r - 1) := ⟨i.val + d, by omega⟩
          by_cases hnext : v ⟨i.val + (d + 1), hd⟩ = true
          · exact hnext
          · have hfalse : v ⟨k.val + 1, by omega⟩ = false := by
              have heq : (⟨k.val + 1, by omega⟩ : Fin r) = ⟨i.val + (d + 1), hd⟩ :=
                Fin.ext (by dsimp [k]; omega)
              rw [heq]
              exact Bool.eq_false_iff.mpr hnext
            have htrue : v ⟨k.val, by omega⟩ = true := hprev
            exact False.elim (hno_adj ⟨k, htrue, hfalse⟩)
      have hij_val : i.val ≤ j.val := hij
      have hjeq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin r) = j :=
        Fin.ext (by dsimp only; omega)
      have := hstep (j.val - i.val) (by omega)
      rwa [hjeq] at this
    obtain ⟨k₀, hk₀⟩ := hex_adj
    let adjTerm : Fin (r - 1) → ℝ := fun k =>
      if v ⟨k.val, by omega⟩ = true ∧ v ⟨k.val + 1, by omega⟩ = false then μ v else 0
    calc
      μ v = adjTerm k₀ := by
          dsimp only [adjTerm]
          rw [if_pos hk₀]
      _ ≤ ∑ k : Fin (r - 1), adjTerm k := by
          refine Finset.single_le_sum (fun k _ => ?_) (Finset.mem_univ k₀)
          dsimp only [adjTerm]
          split_ifs
          · exact hμ v
          · exact le_rfl

end Collatz.SharedBinomialInfluences
