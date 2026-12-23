import Collatz.Statements
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Asymmetric Two-Support `O(1/R)` Long-Lag Decay and Sign Reversal (`W1910` §§3–4)

This module machine-checks the analytical core of `W1910` / `N4625`
(*"A faster bound at long lags forces a sign reversal in the actual sibling correlations"*,
TK517, inbox `#13654`), including an explicit verification of **both** support lengths in §3:

1. **§3 Support Verification & Pointwise Translate-Overlap Count (`W1910` lines 142–166)**:
   - Concrete Collatz log-step constants `collatzAlpha = log₂ 3` and `collatzBeta = 2 - log₂ 3`,
     with `1 / 3 < collatzBeta` and `collatzBeta < 1 / 2`.
   - **First support `[0, 4m]`** (`U₀ = 1_{[0, 4m]} U`): contains `[m/2, 3m]` under any shift of
     magnitude `≤ m/2`, and for any `β > 0`, `W ≥ 0`, every `y : ℝ`, and every `L : ℕ`, the set
     of active shift indices `activeIdx W β L y` (and `nonzeroShiftIdx U₀ β L y` for `U₀`
     supported on `[0, W]`) has cardinality at most `⌊W / β⌋₊ + 1`, hence `≤ 1 + W / β` in `ℝ`
     (`1 + 4m / β` on closed `[0, 4m]`, even at boundary lattice points `y = W = k β`).
   - **Second support `[⌊β L⌋, 10 L]`** (`V = 1_{[⌊β L⌋, 10 L]} H`): for `R ≥ 4`, `L = R m`,
     `0 < β ≤ 9 / 4` (in particular for `collatzBeta`), every `y ∈ [0, 4m]`, and every
     `2L ≤ t ≤ 4L`, the shifted point `y + t β` lies inside `[⌊β L⌋, 10 L]` (in fact inside
     `[2 β L, (1 + 4 β) L] ⊆ [⌊β L⌋, 3 L]` for `collatzBeta < 1 / 2`), confirming `W1910` line 154
     that the later cutoff is identically `1` on all translates of `[0, 4m]` used in `Q`.
2. **§3 Pointwise Cauchy-Schwarz & Discrete / Lebesgue `L²` Norm Gain (`W1910` Eq. line 165)**:
   - Pointwise bound `((Pstar β L U₀) y) ^ 2 ≤ ((1 + W / β) / L) * ((1 / L) * ∑ (U₀ (y - i β)) ^ 2)`.
   - Discrete finite-grid `L²` bound on any `G : Finset ℝ` covering `{z | U₀ z ≠ 0}`, plus exact
     discrete translation invariance when `G` also covers `{z + i β | U₀ z ≠ 0}`.
   - Bochner / Lebesgue integral `L²` bound on `ℝ`:
     `∫ y, ((Pstar β L U₀) y) ^ 2 ≤ ((1 + W / β) / L) * ∫ y, (U₀ y) ^ 2`,
     and `[0, 4m]` specialization `(1 + 4 * m / β) / L`.
3. **§3 Self-Bounding Absorption Inequality (`W1910` lines 171–181)**:
   - Using `a b ≤ a² / 2 + b² / 2` with `a = √‖U₀‖₂²` before averaging and cancelling `(1 / 2) Q`
     gives the exact `R`-uniform constant
     `Q ≤ ((1 / m + 4 / β) * C_late / R) * T_L + 2 * err₁ + err₂`,
     and for `m ≥ 1`, `Q ≤ ((1 + 4 / β) * C_late / R) * T_L + 2 * err₁ + err₂`.
4. **§4 Markov Band-Retention Lemma (`W1910` lines 198–205)**:
   - Discarding bands with `T_{Rm} > (2 B_tot / (c_* S)) S_m` from weighted good bands carrying
     `≥ c_* S` first mass and `≤ B_tot` late mass retains at least `(c_* / 2) S` weighted first mass.
5. **§4 Centered Binomial Kernel & Sign-Reversal Theorems 1 & 2 (`W1910` Eq. (2), lines 210–231)**:
   - Centered binomial distribution `binomKernel s j = 4^(-s) * C(2s, s + j)` on `Icc (-s) s`:
     nonnegativity, even symmetry, exact normalization `∑_{j=-s}^s binomKernel s j = 1`, and
     sub-probability `≤ 1` on arbitrary `T : Finset ℤ`.
   - **Theorem 1**: Existence of `k_* ∈ Icc (-K₁) K₁ \ Icc (-k₀) k₀` (`k₀ < |k_*| ≤ K₁`) with
     `C_corr k_* ≤ -(c_pos * p_center - B_long - B_tail)`.
   - **Theorem 2**: Propagation via Eq. (9) discrete Lipschitz smoothness across the entire shift
     interval `|k - k_*| ≤ r`, establishing `C_corr k ≤ -Δ / 2 < 0`, together with the combined
     `W1910` Eq. (2) sign-reversal theorem for `binomKernel s`.
-/

namespace Collatz.LongLagSignReversal

open scoped BigOperators
open MeasureTheory

/-! ## Section 1: Concrete Collatz Drift Constants and §3 Two-Support Geometry -/

/-- Logarithmic odd-step slope `α = log₂ 3` from `W1910` §1 line 20. -/
noncomputable def collatzAlpha : ℝ :=
  Real.log 3 / Real.log 2

/-- Logarithmic shortcut drift `β = 2 - log₂ 3` from `W1910` §1 line 20. -/
noncomputable def collatzBeta : ℝ :=
  2 - collatzAlpha

/-- `3 / 2 < log₂ 3 < 5 / 3`, proved from `2^3 = 8 < 9 = 3^2` and `3^3 = 27 < 32 = 2^5`. -/
theorem collatzAlpha_bounds : 3 / 2 < collatzAlpha ∧ collatzAlpha < 5 / 3 := by
  unfold collatzAlpha
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow : 3 * Real.log 2 < 2 * Real.log 3 := by
    have h1 : (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    have h2 : (2 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ (2 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [h1, h2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hhigh : 3 * Real.log 3 < 5 * Real.log 2 := by
    have h1 : (3 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ (3 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    have h2 : (5 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (5 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [h1, h2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  constructor
  · rw [lt_div_iff₀ hlog2_pos]
    linarith
  · rw [div_lt_iff₀ hlog2_pos]
    linarith

/-- `1 / 3 < collatzBeta < 1 / 2` (in particular `0 < collatzBeta` and `collatzBeta ≤ 1`). -/
theorem collatzBeta_bounds : 1 / 3 < collatzBeta ∧ collatzBeta < 1 / 2 := by
  unfold collatzBeta
  obtain ⟨h1, h2⟩ := collatzAlpha_bounds
  constructor <;> linarith

theorem collatzBeta_pos : 0 < collatzBeta := by
  linarith [collatzBeta_bounds.1]

/-- **First support containment (`W1910` §3 line 142)**:
The truncated first-factor window `[0, 4m]` contains every point `u + s` coming from the first band
`I_m ⊆ [m/2, 3m]` under any combined shift `|s| ≤ δ` with `δ ≤ m / 2` (room `m / 2` on the left
and `m` on the right). -/
theorem first_support_contains_shifted_band {m u s δ : ℝ}
    (hu_low : m / 2 ≤ u) (hu_high : u ≤ 3 * m)
    (hδ : δ ≤ m / 2) (hs : |s| ≤ δ) :
    0 ≤ u + s ∧ u + s ≤ 4 * m := by
  have hs_bounds := abs_le.mp hs
  have hm_nonneg : 0 ≤ m := by linarith
  constructor <;> linarith

/-- **Second support containment (`W1910` §3 line 154)**:
For `R ≥ 4`, `m ≥ 0`, `L = R * m`, and `0 < β ≤ 9 / 4` (which holds with wide margin for
`collatzBeta < 1 / 2`), every point `y ∈ [0, 4m]` shifted by `t β` with `2L ≤ t ≤ 4L` satisfies
`⌊β L⌋ ≤ y + t β ≤ 10 L`. Hence the later cutoff `1_{[⌊β L⌋, 10 L]}` in `V` is identically `1`
on all translates of `[0, 4m]` appearing in `Q`. -/
theorem second_support_contains_translates {β m y t : ℝ} {R : ℕ}
    (hβ_pos : 0 < β) (hβ_upper : β ≤ 9 / 4) (hR : 4 ≤ R) (hm : 0 ≤ m)
    (hy_low : 0 ≤ y) (hy_high : y ≤ 4 * m)
    (ht_low : 2 * ((R : ℝ) * m) ≤ t) (ht_high : t ≤ 4 * ((R : ℝ) * m)) :
    ((Int.floor (β * ((R : ℝ) * m)) : ℤ) : ℝ) ≤ y + t * β ∧
      y + t * β ≤ 10 * ((R : ℝ) * m) := by
  set L : ℝ := (R : ℝ) * m
  have hR_real : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have h4m_le_L : 4 * m ≤ L := by
    dsimp [L]
    nlinarith
  have hL_nonneg : 0 ≤ L := by linarith
  have hfloor : ((Int.floor (β * L) : ℤ) : ℝ) ≤ β * L := Int.floor_le (β * L)
  have h_tβ_low : 2 * (β * L) ≤ t * β := by
    have := mul_le_mul_of_nonneg_right ht_low (le_of_lt hβ_pos)
    linarith
  have h_tβ_high : t * β ≤ 4 * L * (9 / 4) := by
    have h1 : t * β ≤ (4 * L) * β := mul_le_mul_of_nonneg_right ht_high (le_of_lt hβ_pos)
    have h2 : (4 * L) * β ≤ (4 * L) * (9 / 4) := by
      apply mul_le_mul_of_nonneg_left hβ_upper
      linarith
    exact le_trans h1 h2
  constructor
  · have hβL_nonneg : 0 ≤ β * L := mul_nonneg (le_of_lt hβ_pos) hL_nonneg
    linarith
  · linarith

/-- Specialization of `second_support_contains_translates` to `collatzBeta = 2 - log₂ 3`, showing
the sharper upper bound `y + t * collatzBeta ≤ 3 * L ≤ 10 * L`. -/
theorem second_support_contains_collatz_translates {m y t : ℝ} {R : ℕ}
    (hR : 4 ≤ R) (hm : 0 ≤ m)
    (hy_low : 0 ≤ y) (hy_high : y ≤ 4 * m)
    (ht_low : 2 * ((R : ℝ) * m) ≤ t) (ht_high : t ≤ 4 * ((R : ℝ) * m)) :
    ((Int.floor (collatzBeta * ((R : ℝ) * m)) : ℤ) : ℝ) ≤ y + t * collatzBeta ∧
      y + t * collatzBeta ≤ 3 * ((R : ℝ) * m) := by
  set L : ℝ := (R : ℝ) * m
  obtain ⟨hβ1, hβ2⟩ := collatzBeta_bounds
  have hR_real : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have h4m_le_L : 4 * m ≤ L := by dsimp [L]; nlinarith
  have hL_nonneg : 0 ≤ L := by linarith
  have hfloor : ((Int.floor (collatzBeta * L) : ℤ) : ℝ) ≤ collatzBeta * L :=
    Int.floor_le (collatzBeta * L)
  have hβ_nonneg : 0 ≤ collatzBeta := by linarith
  have h4L_nonneg : 0 ≤ 4 * L := by linarith
  have h_tβ_low : 2 * (collatzBeta * L) ≤ t * collatzBeta := by
    have := mul_le_mul_of_nonneg_right ht_low hβ_nonneg
    linarith
  have h_tβ_high : t * collatzBeta ≤ (4 * L) * (1 / 2) := by
    have h1 : t * collatzBeta ≤ (4 * L) * collatzBeta :=
      mul_le_mul_of_nonneg_right ht_high hβ_nonneg
    have h2 : (4 * L) * collatzBeta ≤ (4 * L) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (le_of_lt hβ2) h4L_nonneg
    exact le_trans h1 h2
  constructor
  · have : 0 ≤ collatzBeta * L := mul_nonneg hβ_nonneg hL_nonneg
    linarith
  · linarith

/-! ## Section 2: Pointwise Translate-Overlap Count & Cauchy-Schwarz Bound (`W1910` §3) -/

/-- Set of shift indices `i ∈ range L` for which `y - i β` lands in the closed support `[0, W]`. -/
noncomputable def activeIdx (W β : ℝ) (L : ℕ) (y : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.range L).filter (fun i => 0 ≤ y - (i : ℝ) * β ∧ y - (i : ℝ) * β ≤ W)

/-- Set of shift indices `i ∈ range L` for which the translate `U₀ (y - i β)` is nonzero. -/
noncomputable def nonzeroShiftIdx (U₀ : ℝ → ℝ) (β : ℝ) (L : ℕ) (y : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.range L).filter (fun i => U₀ (y - (i : ℝ) * β) ≠ 0)

/-- If `U₀` vanishes outside `[0, W]`, every nonzero translate index belongs to `activeIdx`. -/
theorem nonzeroShiftIdx_subset_activeIdx {U₀ : ℝ → ℝ} {W β : ℝ}
    (hsupp : ∀ z : ℝ, (z < 0 ∨ W < z) → U₀ z = 0) (L : ℕ) (y : ℝ) :
    nonzeroShiftIdx U₀ β L y ⊆ activeIdx W β L y := by
  intro i hi
  simp only [nonzeroShiftIdx, Finset.mem_filter, Finset.mem_range] at hi
  simp only [activeIdx, Finset.mem_filter, Finset.mem_range]
  refine ⟨hi.1, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact hi.2 (hsupp _ (Or.inl hlt))
  · by_contra hgt
    push Not at hgt
    exact hi.2 (hsupp _ (Or.inr hgt))

/-- **Pointwise Translate-Overlap Count Lemma (`W1910` §3 line 162)**:
For `0 < β` and `0 ≤ W`, at every point `y : ℝ` at most `⌊W / β⌋₊ + 1` indices `i < L` satisfy
`y - i β ∈ [0, W]`, even including both closed endpoints `0` and `W`. -/
theorem card_activeIdx_le {W β : ℝ} (hβ : 0 < β) (_hW : 0 ≤ W) (L : ℕ) (y : ℝ) :
    (activeIdx W β L y).card ≤ Nat.floor (W / β) + 1 := by
  classical
  set S := activeIdx W β L y
  by_cases hS : S.Nonempty
  · let i₀ := S.min' hS
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
    simp only [S, activeIdx, Finset.mem_filter] at hi₀_mem
    have hsub : S ⊆ (Finset.range (Nat.floor (W / β) + 1)).image (fun d => i₀ + d) := by
      intro i hi
      have hi₀_le : i₀ ≤ i := Finset.min'_le S i hi
      have hi_mem : i ∈ activeIdx W β L y := hi
      simp only [activeIdx, Finset.mem_filter] at hi_mem
      have hdiff_mul : ((i - i₀ : ℕ) : ℝ) * β ≤ W := by
        rw [Nat.cast_sub hi₀_le]
        linarith [hi₀_mem.2.2, hi_mem.2.1]
      have hdiff_div : ((i - i₀ : ℕ) : ℝ) ≤ W / β := by
        rw [le_div_iff₀ hβ]
        exact hdiff_mul
      have hdiff_floor : i - i₀ ≤ Nat.floor (W / β) :=
        Nat.le_floor hdiff_div
      rw [Finset.mem_image]
      refine ⟨i - i₀, ?_, Nat.add_sub_of_le hi₀_le⟩
      rw [Finset.mem_range]
      omega
    calc S.card
        ≤ ((Finset.range (Nat.floor (W / β) + 1)).image (fun d => i₀ + d)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (Nat.floor (W / β) + 1)).card := Finset.card_image_le
      _ = Nat.floor (W / β) + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.card_empty]
    exact Nat.zero_le _

/-- Real-cast corollary of `card_activeIdx_le`: `((activeIdx W β L y).card : ℝ) ≤ 1 + W / β`. -/
theorem card_activeIdx_le_real {W β : ℝ} (hβ : 0 < β) (hW : 0 ≤ W) (L : ℕ) (y : ℝ) :
    ((activeIdx W β L y).card : ℝ) ≤ 1 + W / β := by
  have hnat := card_activeIdx_le hβ hW L y
  have hcast : ((activeIdx W β L y).card : ℝ) ≤ ((Nat.floor (W / β) + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hfloor : (Nat.floor (W / β) : ℝ) ≤ W / β :=
    Nat.floor_le (div_nonneg hW (le_of_lt hβ))
  push_cast at hcast
  linarith

/-- Nonzero translate count bound for any `U₀ : ℝ → ℝ` supported on `[0, W]`. -/
theorem card_nonzeroShiftIdx_le {U₀ : ℝ → ℝ} {W β : ℝ}
    (hβ : 0 < β) (hW : 0 ≤ W)
    (hsupp : ∀ z : ℝ, (z < 0 ∨ W < z) → U₀ z = 0) (L : ℕ) (y : ℝ) :
    (nonzeroShiftIdx U₀ β L y).card ≤ Nat.floor (W / β) + 1 :=
  le_trans (Finset.card_le_card (nonzeroShiftIdx_subset_activeIdx hsupp L y))
    (card_activeIdx_le hβ hW L y)

/-- Real-cast nonzero translate count bound: at most `1 + W / β` of the `L` translates are nonzero. -/
theorem card_nonzeroShiftIdx_le_real {U₀ : ℝ → ℝ} {W β : ℝ}
    (hβ : 0 < β) (hW : 0 ≤ W)
    (hsupp : ∀ z : ℝ, (z < 0 ∨ W < z) → U₀ z = 0) (L : ℕ) (y : ℝ) :
    ((nonzeroShiftIdx U₀ β L y).card : ℝ) ≤ 1 + W / β := by
  have hle : ((nonzeroShiftIdx U₀ β L y).card : ℝ) ≤ ((activeIdx W β L y).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (nonzeroShiftIdx_subset_activeIdx hsupp L y)
  exact le_trans hle (card_activeIdx_le_real hβ hW L y)

/-- Exact `[0, 4m]` specialization verifying `W1910` line 162 (`1 + 4m / β`). -/
theorem card_nonzeroShiftIdx_four_mul_le_real {U₀ : ℝ → ℝ} {m β : ℝ}
    (hβ : 0 < β) (hm : 0 ≤ m)
    (hsupp : ∀ z : ℝ, (z < 0 ∨ 4 * m < z) → U₀ z = 0) (L : ℕ) (y : ℝ) :
    ((nonzeroShiftIdx U₀ β L y).card : ℝ) ≤ 1 + 4 * m / β :=
  card_nonzeroShiftIdx_le_real hβ (by linarith) hsupp L y

/-- Adjoint backward-shift averaging operator
`(P^* U₀)(y) = (1 / L) * ∑_{i=0}^{L-1} U₀(y - i β)` from `W1910` §3 line 125 & 159. -/
noncomputable def Pstar (β : ℝ) (L : ℕ) (U₀ : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 / (L : ℝ)) * ∑ i ∈ Finset.range L, U₀ (y - (i : ℝ) * β)

/-- **Pointwise Cauchy-Schwarz Squared-Average Bound (`W1910` §3 lines 162–165)**:
For `U₀` supported on `[0, W]`, `0 < β`, `0 ≤ W`, `1 ≤ L`, and every `y : ℝ`:
`((Pstar β L U₀) y)^2 ≤ ((1 + W / β) / L) * ((1 / L) * ∑_{i < L} (U₀(y - i β))^2)`. -/
theorem Pstar_sq_le {U₀ : ℝ → ℝ} {W β : ℝ} {L : ℕ}
    (hβ : 0 < β) (hW : 0 ≤ W)
    (hsupp : ∀ z : ℝ, (z < 0 ∨ W < z) → U₀ z = 0)
    (_hL : 1 ≤ L) (y : ℝ) :
    ((Pstar β L U₀) y) ^ 2 ≤
      ((1 + W / β) / (L : ℝ)) *
        ((1 / (L : ℝ)) * ∑ i ∈ Finset.range L, (U₀ (y - (i : ℝ) * β)) ^ 2) := by
  classical
  set S := activeIdx W β L y
  have hS_sub : S ⊆ Finset.range L := Finset.filter_subset _ _
  have hsum_eq :
      ∑ i ∈ Finset.range L, U₀ (y - (i : ℝ) * β) =
        ∑ i ∈ S, (1 : ℝ) * U₀ (y - (i : ℝ) * β) := by
    rw [← Finset.sum_subset hS_sub]
    · refine Finset.sum_congr rfl ?_
      intro i _
      ring
    · intro i hiRange hiNotS
      simp only [S, activeIdx, Finset.mem_filter] at hiNotS
      have h_out : y - (i : ℝ) * β < 0 ∨ W < y - (i : ℝ) * β := by
        by_cases h1 : 0 ≤ y - (i : ℝ) * β
        · right
          by_contra h2
          push Not at h2
          exact hiNotS ⟨hiRange, h1, h2⟩
        · left
          linarith
      exact hsupp _ h_out
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => U₀ (y - (i : ℝ) * β))
  have hones : ∑ _i ∈ S, (1 : ℝ) ^ 2 = (S.card : ℝ) := by
    simp
  have hcard : (S.card : ℝ) ≤ 1 + W / β := card_activeIdx_le_real hβ hW L y
  have hsq_sub :
      ∑ i ∈ S, (U₀ (y - (i : ℝ) * β)) ^ 2 ≤
        ∑ i ∈ Finset.range L, (U₀ (y - (i : ℝ) * β)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => sq_nonneg _)
  have hsum_sq_le :
      (∑ i ∈ Finset.range L, U₀ (y - (i : ℝ) * β)) ^ 2 ≤
        (1 + W / β) * ∑ i ∈ Finset.range L, (U₀ (y - (i : ℝ) * β)) ^ 2 := by
    rw [hsum_eq]
    calc (∑ i ∈ S, (1 : ℝ) * U₀ (y - (i : ℝ) * β)) ^ 2
        ≤ (∑ _i ∈ S, (1 : ℝ) ^ 2) * ∑ i ∈ S, (U₀ (y - (i : ℝ) * β)) ^ 2 := hcs
      _ = (S.card : ℝ) * ∑ i ∈ S, (U₀ (y - (i : ℝ) * β)) ^ 2 := by rw [hones]
      _ ≤ (1 + W / β) * ∑ i ∈ Finset.range L, (U₀ (y - (i : ℝ) * β)) ^ 2 := by
          apply mul_le_mul hcard hsq_sub
          · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          · have : 0 ≤ W / β := div_nonneg hW (le_of_lt hβ)
            linarith
  unfold Pstar
  rw [mul_pow]
  have hscale : 0 ≤ (1 / (L : ℝ)) ^ 2 := sq_nonneg _
  calc (1 / (L : ℝ)) ^ 2 * (∑ i ∈ Finset.range L, U₀ (y - (i : ℝ) * β)) ^ 2
      ≤ (1 / (L : ℝ)) ^ 2 * ((1 + W / β) * ∑ i ∈ Finset.range L, (U₀ (y - (i : ℝ) * β)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_sq_le hscale
    _ = ((1 + W / β) / (L : ℝ)) *
          ((1 / (L : ℝ)) * ∑ i ∈ Finset.range L, (U₀ (y - (i : ℝ) * β)) ^ 2) := by
        ring

/-! ## Section 3: Discrete & Measure-Integrated `L²` Norm Gain (`W1910` Eq. line 165) -/

/-- On any finite grid `G : Finset ℝ` containing the nonzero support of `U₀`, shifting by `c`
never increases the discrete `L²` sum `∑_{y ∈ G} (U₀(y - c))^2 ≤ ∑_{y ∈ G} (U₀ y)^2`. -/
theorem sum_translate_sq_le_of_support {G : Finset ℝ} {U₀ : ℝ → ℝ}
    (hG : ∀ z : ℝ, U₀ z ≠ 0 → z ∈ G) (c : ℝ) :
    ∑ y ∈ G, (U₀ (y - c)) ^ 2 ≤ ∑ y ∈ G, (U₀ y) ^ 2 := by
  classical
  have hinj : Function.Injective (fun y : ℝ => y - c) := fun y₁ y₂ h => sub_left_inj.mp h
  rw [← Finset.sum_image (f := fun z : ℝ => (U₀ z) ^ 2) (fun y₁ _ y₂ _ h => hinj h)]
  set Gc := G.image (fun y : ℝ => y - c)
  set G₀ := Gc.filter (fun z : ℝ => U₀ z ≠ 0)
  have h1 : ∑ z ∈ Gc, (U₀ z) ^ 2 = ∑ z ∈ G₀, (U₀ z) ^ 2 := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun z : ℝ => U₀ z ≠ 0) Gc)]
    intro z hzGc hzNot
    simp only [Finset.mem_filter] at hzNot
    push Not at hzNot
    exact sq_eq_zero_iff.mpr (hzNot hzGc)
  have hG₀_sub : G₀ ⊆ G := by
    intro z hz
    simp only [G₀, Finset.mem_filter] at hz
    exact hG z hz.2
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg hG₀_sub (fun _ _ _ => sq_nonneg _)

/-- When `G` contains both `{z | U₀ z ≠ 0}` and `{z + c | U₀ z ≠ 0}`, the discrete `L²` sum is
strictly shift-invariant: `∑_{y ∈ G} (U₀(y - c))^2 = ∑_{y ∈ G} (U₀ y)^2`. -/
theorem sum_translate_sq_eq_of_cover {G : Finset ℝ} {U₀ : ℝ → ℝ} (c : ℝ)
    (hG : ∀ z : ℝ, U₀ z ≠ 0 → z ∈ G)
    (hGc : ∀ z : ℝ, U₀ z ≠ 0 → z + c ∈ G) :
    ∑ y ∈ G, (U₀ (y - c)) ^ 2 = ∑ y ∈ G, (U₀ y) ^ 2 := by
  apply le_antisymm (sum_translate_sq_le_of_support hG c)
  classical
  set S₀ := G.filter (fun z : ℝ => U₀ z ≠ 0)
  have h1 : ∑ z ∈ G, (U₀ z) ^ 2 = ∑ z ∈ S₀, (U₀ z) ^ 2 := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun z : ℝ => U₀ z ≠ 0) G)]
    intro z hzG hzNot
    simp only [Finset.mem_filter] at hzNot
    push Not at hzNot
    exact sq_eq_zero_iff.mpr (hzNot hzG)
  have hinj : Function.Injective (fun z : ℝ => z + c) :=
    fun _ _ (h : _ + c = _ + c) => by linarith
  have himg_sub : S₀.image (fun z : ℝ => z + c) ⊆ G := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    simp only [S₀, Finset.mem_filter] at hz
    exact hGc z hz.2
  rw [h1]
  calc ∑ z ∈ S₀, (U₀ z) ^ 2
      = ∑ z ∈ S₀, (U₀ ((z + c) - c)) ^ 2 := by
          refine Finset.sum_congr rfl (fun z _ => ?_)
          ring_nf
    _ = ∑ y ∈ S₀.image (fun z : ℝ => z + c), (U₀ (y - c)) ^ 2 := by
          rw [Finset.sum_image (fun z₁ _ z₂ _ h => hinj h)]
    _ ≤ ∑ y ∈ G, (U₀ (y - c)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => sq_nonneg _)

/-- **Discrete Finite-Grid `L²` Norm Gain (`W1910` §3 Eq. line 165, discrete form)**:
On any finite grid `G : Finset ℝ` covering `{z | U₀ z ≠ 0}`, for `U₀` supported on `[0, W]`,
`0 < β`, `0 ≤ W`, and `1 ≤ L`:
`∑_{y ∈ G} ((Pstar β L U₀) y)^2 ≤ ((1 + W / β) / L) * ∑_{y ∈ G} (U₀ y)^2`. -/
theorem sum_Pstar_sq_le {G : Finset ℝ} {U₀ : ℝ → ℝ} {W β : ℝ} {L : ℕ}
    (hβ : 0 < β) (hW : 0 ≤ W)
    (hsupp : ∀ z : ℝ, (z < 0 ∨ W < z) → U₀ z = 0)
    (hG : ∀ z : ℝ, U₀ z ≠ 0 → z ∈ G)
    (hL : 1 ≤ L) :
    ∑ y ∈ G, ((Pstar β L U₀) y) ^ 2 ≤
      ((1 + W / β) / (L : ℝ)) * ∑ y ∈ G, (U₀ y) ^ 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have hcoeff1 : 0 ≤ (1 + W / β) / (L : ℝ) := by
    apply div_nonneg _ (le_of_lt hL_pos)
    have : 0 ≤ W / β := div_nonneg hW (le_of_lt hβ)
    linarith
  have hcoeff2 : 0 ≤ 1 / (L : ℝ) := div_nonneg zero_le_one (le_of_lt hL_pos)
  calc ∑ y ∈ G, ((Pstar β L U₀) y) ^ 2
      ≤ ∑ y ∈ G, ((1 + W / β) / (L : ℝ)) *
          ((1 / (L : ℝ)) * ∑ i ∈ Finset.range L, (U₀ (y - (i : ℝ) * β)) ^ 2) :=
        Finset.sum_le_sum (fun y _ => Pstar_sq_le hβ hW hsupp hL y)
    _ = ((1 + W / β) / (L : ℝ)) *
          ((1 / (L : ℝ)) * ∑ i ∈ Finset.range L, ∑ y ∈ G, (U₀ (y - (i : ℝ) * β)) ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((1 + W / β) / (L : ℝ)) *
          ((1 / (L : ℝ)) * ∑ _i ∈ Finset.range L, ∑ y ∈ G, (U₀ y) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hcoeff1
        apply mul_le_mul_of_nonneg_left _ hcoeff2
        exact Finset.sum_le_sum (fun i _ => sum_translate_sq_le_of_support hG ((i : ℝ) * β))
    _ = ((1 + W / β) / (L : ℝ)) * ∑ y ∈ G, (U₀ y) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hL_ne]

/-- Local finite-sum `Integrable` helper (avoiding deprecated aliases). -/
private theorem integrable_finsetSum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact integrable_zero _ _ _
  | @insert a s ha ih =>
      have h_eq : (fun y => ∑ i ∈ insert a s, f i y) =
          (fun y => f a y + ∑ i ∈ s, f i y) := by
        ext y
        exact Finset.sum_insert ha
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- **Bochner / Lebesgue-Integrated `L²` Norm Gain (`W1910` §3 Eq. line 165)**:
For any `U₀ : ℝ → ℝ` supported on `[0, W]` such that `y ↦ (U₀ y)^2` is Lebesgue-integrable on `ℝ`,
and for any `0 < β`, `0 ≤ W`, and `1 ≤ L`:
`∫ y, ((Pstar β L U₀) y)^2 ≤ ((1 + W / β) / L) * ∫ y, (U₀ y)^2`. -/
theorem integral_Pstar_sq_le {U₀ : ℝ → ℝ} {W β : ℝ} {L : ℕ}
    (hβ : 0 < β) (hW : 0 ≤ W)
    (hsupp : ∀ z : ℝ, (z < 0 ∨ W < z) → U₀ z = 0)
    (hint : Integrable (fun y : ℝ => (U₀ y) ^ 2))
    (hL : 1 ≤ L) :
    (∫ y : ℝ, ((Pstar β L U₀) y) ^ 2) ≤
      ((1 + W / β) / (L : ℝ)) * ∫ y : ℝ, (U₀ y) ^ 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have hint_shift : ∀ i ∈ Finset.range L, Integrable (fun y : ℝ => (U₀ (y - (i : ℝ) * β)) ^ 2) :=
    fun i _ => hint.comp_sub_right ((i : ℝ) * β)
  have hint_sum : Integrable (fun y : ℝ => ∑ i ∈ Finset.range L, (U₀ (y - (i : ℝ) * β)) ^ 2) :=
    integrable_finsetSum_local (Finset.range L) hint_shift
  let g : ℝ → ℝ := fun y =>
    ((1 + W / β) / (L : ℝ)) *
      ((1 / (L : ℝ)) * ∑ i ∈ Finset.range L, (U₀ (y - (i : ℝ) * β)) ^ 2)
  have hint_g : Integrable g :=
    (hint_sum.const_mul (1 / (L : ℝ))).const_mul ((1 + W / β) / (L : ℝ))
  have h_mono : (∫ y : ℝ, ((Pstar β L U₀) y) ^ 2) ≤ ∫ y : ℝ, g y := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun y => sq_nonneg _)
    · exact hint_g
    · exact Filter.Eventually.of_forall (fun y => Pstar_sq_le hβ hW hsupp hL y)
  have hg_eq : (∫ y : ℝ, g y) = ((1 + W / β) / (L : ℝ)) * ∫ y : ℝ, (U₀ y) ^ 2 := by
    dsimp only [g]
    rw [integral_const_mul, integral_const_mul, integral_finsetSum (Finset.range L) hint_shift]
    have hshift_eq :
        ∑ i ∈ Finset.range L, (∫ y : ℝ, (U₀ (y - (i : ℝ) * β)) ^ 2) =
          ∑ _i ∈ Finset.range L, (∫ y : ℝ, (U₀ y) ^ 2) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact integral_sub_right_eq_self (fun y : ℝ => (U₀ y) ^ 2) ((i : ℝ) * β)
    rw [hshift_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hL_ne]
  exact hg_eq ▸ h_mono

/-- `[0, 4m]` specialization of `integral_Pstar_sq_le`, matching `W1910` §3 Eq. line 165 verbatim. -/
theorem integral_Pstar_sq_four_mul_le {U₀ : ℝ → ℝ} {m β : ℝ} {L : ℕ}
    (hβ : 0 < β) (hm : 0 ≤ m)
    (hsupp : ∀ z : ℝ, (z < 0 ∨ 4 * m < z) → U₀ z = 0)
    (hint : Integrable (fun y : ℝ => (U₀ y) ^ 2))
    (hL : 1 ≤ L) :
    (∫ y : ℝ, ((Pstar β L U₀) y) ^ 2) ≤
      ((1 + 4 * m / β) / (L : ℝ)) * ∫ y : ℝ, (U₀ y) ^ 2 :=
  integral_Pstar_sq_le hβ (by linarith) hsupp hint hL

/-! ## Section 4: Self-Bounding Absorption Inequality (`W1910` §3 lines 171–181) -/

/-- **Self-Bounding Absorption Inequality (`W1910` §3 lines 171–181)**:
Whenever `Q` is within `err₁` of an inner product bounded by `√normPstarSq * √normPVSq`, where:
1. `normPstarSq ≤ ((1 + 4m/β) / (R m)) * normU₀Sq`,
2. `0 ≤ normPVSq ≤ C_late * T_L`, and
3. `0 ≤ normU₀Sq ≤ Q + err₂`,
splitting `√normU₀Sq * (√gain * √(C_late * T_L)) ≤ (1/2) normU₀Sq + (1/2) gain * C_late * T_L`
and absorbing `(1/2) Q` into the left-hand side cancels the `1/2` factor on the main term, yielding:
`Q ≤ ((1 / m + 4 / β) * C_late / R) * T_L + 2 * err₁ + err₂`. -/
theorem long_lag_self_bounding_absorption
    {Q innerProd normU₀Sq normPstarSq normPVSq T_L err₁ err₂ C_late m β : ℝ} {R : ℕ}
    (hR : 1 ≤ R) (hm : 0 < m) (hβ : 0 < β)
    (hQ_err : |Q - innerProd| ≤ err₁)
    (hcs : |innerProd| ≤ Real.sqrt normPstarSq * Real.sqrt normPVSq)
    (hPstar : normPstarSq ≤ ((1 + 4 * m / β) / ((R : ℝ) * m)) * normU₀Sq)
    (hPV_nonneg : 0 ≤ normPVSq)
    (hPV : normPVSq ≤ C_late * T_L)
    (hU₀_nonneg : 0 ≤ normU₀Sq)
    (hU₀_le : normU₀Sq ≤ Q + err₂) :
    Q ≤ ((1 / m + 4 / β) * C_late / (R : ℝ)) * T_L + 2 * err₁ + err₂ := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  set gain : ℝ := (1 + 4 * m / β) / ((R : ℝ) * m)
  have hgain_pos : 0 < gain := by
    apply div_pos
    · have : 0 < 4 * m / β := div_pos (by linarith) hβ
      linarith
    · exact mul_pos hR_pos hm
  have hgain_nonneg : 0 ≤ gain := le_of_lt hgain_pos
  have hCLate_nonneg : 0 ≤ C_late * T_L := le_trans hPV_nonneg hPV
  have hsqrt1 : Real.sqrt normPstarSq ≤ Real.sqrt (gain * normU₀Sq) :=
    Real.sqrt_le_sqrt hPstar
  have hsqrt2 : Real.sqrt normPVSq ≤ Real.sqrt (C_late * T_L) :=
    Real.sqrt_le_sqrt hPV
  have hinner_le : innerProd ≤ Real.sqrt (gain * normU₀Sq) * Real.sqrt (C_late * T_L) := by
    calc innerProd
        ≤ |innerProd| := le_abs_self innerProd
      _ ≤ Real.sqrt normPstarSq * Real.sqrt normPVSq := hcs
      _ ≤ Real.sqrt (gain * normU₀Sq) * Real.sqrt (C_late * T_L) :=
          mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  set a : ℝ := Real.sqrt normU₀Sq
  set b : ℝ := Real.sqrt gain * Real.sqrt (C_late * T_L)
  have hab_eq : Real.sqrt (gain * normU₀Sq) * Real.sqrt (C_late * T_L) = a * b := by
    dsimp [a, b]
    rw [Real.sqrt_mul hgain_nonneg normU₀Sq]
    ring
  have ha_sq : a ^ 2 = normU₀Sq := Real.sq_sqrt hU₀_nonneg
  have hb_sq : b ^ 2 = gain * (C_late * T_L) := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt hgain_nonneg, Real.sq_sqrt hCLate_nonneg]
  have hamgm : a * b ≤ (1 / 2) * normU₀Sq + (1 / 2) * (gain * (C_late * T_L)) := by
    have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
    linarith [ha_sq, hb_sq, hsq]
  have hQ_sub : Q - innerProd ≤ err₁ := (abs_le.mp hQ_err).2
  have hQ_half : Q ≤ (1 / 2) * (Q + err₂) + (1 / 2) * (gain * (C_late * T_L)) + err₁ := by
    linarith [hQ_sub, hinner_le, hab_eq, hamgm, hU₀_le]
  have hQ_absorbed : Q ≤ gain * (C_late * T_L) + 2 * err₁ + err₂ := by
    linarith
  have hgain_rewrite :
      gain * (C_late * T_L) = ((1 / m + 4 / β) * C_late / (R : ℝ)) * T_L := by
    dsimp [gain]
    field_simp [hR_ne, hm_ne, hβ_ne]
  linarith [hQ_absorbed, hgain_rewrite]

/-- **`R`-Independent Long-Lag Bound for `m ≥ 1` (`W1910` Eq. (1) & line 178)**:
For scales `1 ≤ m`, `1 / m + 4 / β ≤ 1 + 4 / β`, giving the `R`-independent constant
`C = (1 + 4 / β) * C_late` in `Q ≤ (C / R) * T_L + 2 * err₁ + err₂`. -/
theorem long_lag_absorption_uniform_in_R
    {Q innerProd normU₀Sq normPstarSq normPVSq T_L err₁ err₂ C_late m β : ℝ} {R : ℕ}
    (hR : 1 ≤ R) (hm : 1 ≤ m) (hβ : 0 < β)
    (hQ_err : |Q - innerProd| ≤ err₁)
    (hcs : |innerProd| ≤ Real.sqrt normPstarSq * Real.sqrt normPVSq)
    (hPstar : normPstarSq ≤ ((1 + 4 * m / β) / ((R : ℝ) * m)) * normU₀Sq)
    (hPV_nonneg : 0 ≤ normPVSq)
    (hPV : normPVSq ≤ C_late * T_L)
    (hU₀_nonneg : 0 ≤ normU₀Sq)
    (hU₀_le : normU₀Sq ≤ Q + err₂) :
    Q ≤ ((1 + 4 / β) * C_late / (R : ℝ)) * T_L + 2 * err₁ + err₂ := by
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hbase :=
    long_lag_self_bounding_absorption hR hm_pos hβ hQ_err hcs hPstar hPV_nonneg hPV hU₀_nonneg hU₀_le
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hCLate_nonneg : 0 ≤ C_late * T_L := le_trans hPV_nonneg hPV
  have hinv_m : 1 / m ≤ 1 := div_le_one_of_le₀ hm (le_of_lt hm_pos)
  have hfactor : 0 ≤ (C_late * T_L) / (R : ℝ) := div_nonneg hCLate_nonneg (le_of_lt hR_pos)
  have hcmp :
      ((1 / m + 4 / β) * C_late / (R : ℝ)) * T_L ≤
        ((1 + 4 / β) * C_late / (R : ℝ)) * T_L := by
    have h1 : ((1 / m + 4 / β) * C_late / (R : ℝ)) * T_L =
        (1 / m + 4 / β) * ((C_late * T_L) / (R : ℝ)) := by ring
    have h2 : ((1 + 4 / β) * C_late / (R : ℝ)) * T_L =
        (1 + 4 / β) * ((C_late * T_L) / (R : ℝ)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (by linarith) hfactor
  linarith

/-! ## Section 5: Markov Band-Retention Lemma (`W1910` §4 lines 198–205) -/

/-- Good bands retained after discarding bands whose late mass `T_Rm m` exceeds `thresh * S_m m`. -/
noncomputable def retainedBands {α : Type*} (G : Finset α) (S_m T_Rm : α → ℝ) (thresh : ℝ) :
    Finset α :=
  open Classical in
  G.filter (fun m => T_Rm m ≤ thresh * S_m m)

/-- Every retained band obeys the pointwise late-mass ratio bound `T_Rm m ≤ thresh * S_m m`. -/
theorem retainedBands_late_le {α : Type*} {G : Finset α} {S_m T_Rm : α → ℝ} {thresh : ℝ}
    {m : α} (hm : m ∈ retainedBands G S_m T_Rm thresh) :
    T_Rm m ≤ thresh * S_m m := by
  simp only [retainedBands, Finset.mem_filter] at hm
  exact hm.2

/-- **General Threshold Markov Band-Retention Lemma (`W1910` §4 lines 198–205)**:
If weighted good bands `G` carry at least `c_star * S` of first mass (`∑_{m ∈ G} lam m * S_m m`)
and at most `B_tot` of late mass (`∑_{m ∈ G} lam m * T_Rm m`), then for any threshold `thresh > 0`
with `B_tot ≤ thresh * (c_star / 2) * S`, discarding bands with `T_Rm m > thresh * S_m m`
retains at least `(c_star / 2) * S` of weighted first mass. -/
theorem markov_band_retention_of_threshold {α : Type*}
    (G : Finset α) (lam S_m T_Rm : α → ℝ) (c_star S B_tot thresh : ℝ)
    (hthresh : 0 < thresh)
    (hlam : ∀ m ∈ G, 0 ≤ lam m)
    (hTRm : ∀ m ∈ G, 0 ≤ T_Rm m)
    (hgood : c_star * S ≤ ∑ m ∈ G, lam m * S_m m)
    (hlate : ∑ m ∈ G, lam m * T_Rm m ≤ B_tot)
    (hbudget : B_tot ≤ thresh * ((c_star / 2) * S)) :
    (c_star / 2) * S ≤ ∑ m ∈ retainedBands G S_m T_Rm thresh, lam m * S_m m := by
  classical
  set p : α → Prop := fun m => T_Rm m ≤ thresh * S_m m
  have hsplit := Finset.sum_filter_add_sum_filter_not G p (fun m => lam m * S_m m)
  set G_bad := G.filter (fun m => ¬ p m)
  have hbad_mul :
      thresh * (∑ m ∈ G_bad, lam m * S_m m) ≤ ∑ m ∈ G_bad, lam m * T_Rm m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun m hm => ?_)
    simp only [G_bad, p, Finset.mem_filter] at hm
    have hgt : thresh * S_m m < T_Rm m := lt_of_not_ge hm.2
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hgt) (hlam m hm.1)
    linarith
  have hbad_late : ∑ m ∈ G_bad, lam m * T_Rm m ≤ B_tot := by
    calc ∑ m ∈ G_bad, lam m * T_Rm m
        ≤ ∑ m ∈ G, lam m * T_Rm m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun m hm _ => mul_nonneg (hlam m hm) (hTRm m hm))
      _ ≤ B_tot := hlate
  have hbad_le : ∑ m ∈ G_bad, lam m * S_m m ≤ (c_star / 2) * S := by
    have h1 : thresh * (∑ m ∈ G_bad, lam m * S_m m) ≤ thresh * ((c_star / 2) * S) :=
      le_trans hbad_mul (le_trans hbad_late hbudget)
    exact le_of_mul_le_mul_left h1 hthresh
  change (c_star / 2) * S ≤ ∑ m ∈ G.filter p, lam m * S_m m
  linarith [hgood, hsplit, hbad_le]

/-- **Exact Markov Band-Retention Lemma (`W1910` §4 lines 198–205)**:
Given weighted good bands `G` with `∑_{m ∈ G} lam m * S_m m ≥ c_star * S` and weighted late-mass
budget `∑_{m ∈ G} lam m * T_Rm m ≤ B_tot` (`c_star > 0`, `S > 0`), discarding bands with
`T_Rm m > (2 * B_tot / (c_star * S)) * S_m m` retains at least `(c_star / 2) * S` of weighted
first mass (even in the degenerate case `B_tot = 0`). -/
theorem markov_band_retention {α : Type*}
    (G : Finset α) (lam S_m T_Rm : α → ℝ) (c_star S B_tot : ℝ)
    (hc : 0 < c_star) (hS : 0 < S)
    (hlam : ∀ m ∈ G, 0 ≤ lam m)
    (_hSm : ∀ m ∈ G, 0 ≤ S_m m)
    (hTRm : ∀ m ∈ G, 0 ≤ T_Rm m)
    (hgood : c_star * S ≤ ∑ m ∈ G, lam m * S_m m)
    (hlate : ∑ m ∈ G, lam m * T_Rm m ≤ B_tot) :
    (c_star / 2) * S ≤
      ∑ m ∈ retainedBands G S_m T_Rm (2 * B_tot / (c_star * S)), lam m * S_m m := by
  have hB_nonneg : 0 ≤ B_tot :=
    le_trans (Finset.sum_nonneg (fun m hm => mul_nonneg (hlam m hm) (hTRm m hm))) hlate
  rcases eq_or_lt_of_le hB_nonneg with hB0 | hB_pos
  · -- Degenerate zero-budget case `B_tot = 0`: every discarded band has `T_Rm m > 0`, hence `lam m = 0`.
    subst hB0
    classical
    have hthresh0 : (2 * (0 : ℝ) / (c_star * S)) = 0 := by ring
    rw [hthresh0]
    set p : α → Prop := fun m => T_Rm m ≤ 0 * S_m m
    have hsplit := Finset.sum_filter_add_sum_filter_not G p (fun m => lam m * S_m m)
    have hbad_zero : ∑ m ∈ G.filter (fun m => ¬ p m), lam m * S_m m = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      simp only [p, zero_mul, Finset.mem_filter] at hm
      have hT_pos : 0 < T_Rm m := lt_of_not_ge hm.2
      have hsingle : lam m * T_Rm m ≤ ∑ k ∈ G, lam k * T_Rm k :=
        Finset.single_le_sum (fun k hk => mul_nonneg (hlam k hk) (hTRm k hk)) hm.1
      have hprod_zero : lam m * T_Rm m = 0 :=
        le_antisymm (le_trans hsingle hlate) (mul_nonneg (hlam m hm.1) (le_of_lt hT_pos))
      rcases mul_eq_zero.mp hprod_zero with hlam0 | hT0
      · simp [hlam0]
      · linarith
    change (c_star / 2) * S ≤ ∑ m ∈ G.filter p, lam m * S_m m
    have hcS_pos : 0 < c_star * S := mul_pos hc hS
    linarith [hgood, hsplit, hbad_zero, hcS_pos]
  · -- Standard positive-budget case `0 < B_tot`.
    have hcS_pos : 0 < c_star * S := mul_pos hc hS
    have hcS_ne : c_star * S ≠ 0 := ne_of_gt hcS_pos
    have hthresh_pos : 0 < 2 * B_tot / (c_star * S) :=
      div_pos (by linarith) hcS_pos
    have hbudget : B_tot ≤ (2 * B_tot / (c_star * S)) * ((c_star / 2) * S) := by
      have heq : (2 * B_tot / (c_star * S)) * ((c_star / 2) * S) = B_tot := by
        field_simp [hcS_ne]
      linarith
    exact markov_band_retention_of_threshold G lam S_m T_Rm c_star S B_tot
      (2 * B_tot / (c_star * S)) hthresh_pos hlam hTRm hgood hlate hbudget

/-! ## Section 6: Centered Binomial Kernel & Sign-Reversal Theorems 1 & 2 (`W1910` §4) -/

/-- Centered binomial probability distribution `a_s(j) = 4^(-s) * C(2s, s + j)` on
`j ∈ Icc (-s) s` (and `0` outside `Icc (-s) s`), from `W1910` §2 line 85 & §4 Eq. (10). -/
noncomputable def binomKernel (s : ℕ) (j : ℤ) : ℝ :=
  if -(s : ℤ) ≤ j ∧ j ≤ (s : ℤ) then
    ((4 : ℝ) ^ s)⁻¹ * (((2 * s).choose ((s : ℤ) + j).toNat) : ℝ)
  else
    0

/-- Pointwise nonnegativity of `binomKernel`. -/
theorem binomKernel_nonneg (s : ℕ) (j : ℤ) : 0 ≤ binomKernel s j := by
  unfold binomKernel
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) s)) (Nat.cast_nonneg _)
  · exact le_refl 0

/-- Support property: `binomKernel s j = 0` outside `Finset.Icc (-s) s`. -/
theorem binomKernel_eq_zero_of_not_mem {s : ℕ} {j : ℤ}
    (hj : j ∉ Finset.Icc (-(s : ℤ)) (s : ℤ)) :
    binomKernel s j = 0 := by
  unfold binomKernel
  rw [Finset.mem_Icc] at hj
  exact if_neg hj

/-- Even symmetry `a_s(-j) = a_s(j)` (`W1910` §3 line 154). -/
theorem binomKernel_symm (s : ℕ) (j : ℤ) : binomKernel s (-j) = binomKernel s j := by
  unfold binomKernel
  by_cases hj : -(s : ℤ) ≤ j ∧ j ≤ (s : ℤ)
  · have hneg : -(s : ℤ) ≤ -j ∧ -j ≤ (s : ℤ) := ⟨by linarith, by linarith⟩
    rw [if_pos hneg, if_pos hj]
    congr 2
    set k : ℕ := ((s : ℤ) + j).toNat
    have hk_le : k ≤ 2 * s := by
      dsimp [k]
      omega
    have hneg_eq : ((s : ℤ) + -j).toNat = 2 * s - k := by
      dsimp [k]
      omega
    rw [hneg_eq]
    exact Nat.choose_symm hk_le
  · have hneg : ¬ (-(s : ℤ) ≤ -j ∧ -j ≤ (s : ℤ)) := by
      intro h
      exact hj ⟨by linarith, by linarith⟩
    rw [if_neg hneg, if_neg hj]

/-- Exact probability normalization `∑_{j = -s}^{s} a_s(j) = 1`. -/
theorem sum_binomKernel_Icc (s : ℕ) :
    ∑ j ∈ Finset.Icc (-(s : ℤ)) (s : ℤ), binomKernel s j = 1 := by
  have himg :
      Finset.Icc (-(s : ℤ)) (s : ℤ) =
        (Finset.range (2 * s + 1)).image (fun m : ℕ => (m : ℤ) - (s : ℤ)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(j + (s : ℤ)).toNat, ?_, ?_⟩ <;> omega
    · rintro ⟨m, hm, rfl⟩
      omega
  have hinj : Function.Injective (fun m : ℕ => (m : ℤ) - (s : ℤ)) := by
    intro m₁ m₂ (h : (m₁ : ℤ) - (s : ℤ) = (m₂ : ℤ) - (s : ℤ))
    omega
  rw [himg, Finset.sum_image (fun m₁ _ m₂ _ h => hinj h)]
  have hterm :
      ∑ m ∈ Finset.range (2 * s + 1), binomKernel s ((m : ℤ) - (s : ℤ)) =
        ∑ m ∈ Finset.range (2 * s + 1), ((4 : ℝ) ^ s)⁻¹ * (((2 * s).choose m) : ℝ) := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mem_range] at hm
    unfold binomKernel
    have hcond : -(s : ℤ) ≤ (m : ℤ) - (s : ℤ) ∧ (m : ℤ) - (s : ℤ) ≤ (s : ℤ) := by omega
    rw [if_pos hcond]
    have hidx : ((s : ℤ) + ((m : ℤ) - (s : ℤ))).toNat = m := by omega
    rw [hidx]
  rw [hterm, ← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_range_choose (2 * s)]
  have hpow : (((2 ^ (2 * s) : ℕ)) : ℝ) = (4 : ℝ) ^ s := by
    push_cast
    rw [pow_mul]
    norm_num
  rw [hpow]
  exact inv_mul_cancel₀ (pow_ne_zero s (by norm_num))

/-- Sub-probability bound: on any finite subset `T : Finset ℤ`, `∑_{j ∈ T} binomKernel s j ≤ 1`. -/
theorem sum_binomKernel_le_one (s : ℕ) (T : Finset ℤ) :
    ∑ j ∈ T, binomKernel s j ≤ 1 := by
  classical
  set I := Finset.Icc (-(s : ℤ)) (s : ℤ)
  have hrest : ∑ j ∈ T, binomKernel s j = ∑ j ∈ T ∩ I, binomKernel s j := by
    rw [← Finset.sum_subset Finset.inter_subset_left]
    intro j hjT hjNotInter
    have hjNotI : j ∉ I := fun hjI => hjNotInter (Finset.mem_inter.mpr ⟨hjT, hjI⟩)
    exact binomKernel_eq_zero_of_not_mem hjNotI
  rw [hrest, ← sum_binomKernel_Icc s]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun j _ _ => binomKernel_nonneg s j)

/-- **Theorem 1 — Existence of Strictly Negative Shift `k_*` (`W1910` §4 lines 225–231)**:
Given central window `I_pos = Icc (-k₀) k₀`, intermediate window `I_mid = Icc (-K₁) K₁`
(`0 ≤ k₀ ≤ K₁`), and `support` (`I_mid ⊆ support`) such that:
1. `∀ k ∈ I_pos, c_pos ≤ C_corr k` (`0 < c_pos`), `∀ k ∈ I_pos, 0 ≤ w k`, and
   `p_center ≤ ∑_{k ∈ I_pos} w k`,
2. `∑_{k ∈ support} w k * C_corr k ≤ B_long`,
3. `|∑_{k ∈ support \ I_mid} w k * C_corr k| ≤ B_tail`,
4. Budget gap `0 < c_pos * p_center - B_long - B_tail`, and
5. Sub-probability on `I_mid \ I_pos`: `∀ k ∈ I_mid \ I_pos, 0 ≤ w k` and
   `∑_{k ∈ I_mid \ I_pos} w k ≤ 1`,
there exists an intermediate shift `k_* ∈ I_mid \ I_pos` (so `k₀ < |k_*| ≤ K₁`) satisfying
`C_corr k_* ≤ -(c_pos * p_center - B_long - B_tail)`. -/
theorem exists_negative_correlation_shift
    {C_corr w : ℤ → ℝ} {support : Finset ℤ} {k₀ K₁ : ℤ}
    {c_pos p_center B_long B_tail : ℝ}
    (_hk₀ : 0 ≤ k₀) (hk₀K₁ : k₀ ≤ K₁)
    (hmid_sub : Finset.Icc (-K₁) K₁ ⊆ support)
    (hc_pos : 0 < c_pos)
    (hC_center : ∀ k ∈ Finset.Icc (-k₀) k₀, c_pos ≤ C_corr k)
    (hw_center_nonneg : ∀ k ∈ Finset.Icc (-k₀) k₀, 0 ≤ w k)
    (hp_center : p_center ≤ ∑ k ∈ Finset.Icc (-k₀) k₀, w k)
    (hlong : ∑ k ∈ support, w k * C_corr k ≤ B_long)
    (htail : |∑ k ∈ support \ Finset.Icc (-K₁) K₁, w k * C_corr k| ≤ B_tail)
    (hgap : 0 < c_pos * p_center - B_long - B_tail)
    (hw_inter_nonneg : ∀ k ∈ Finset.Icc (-K₁) K₁ \ Finset.Icc (-k₀) k₀, 0 ≤ w k)
    (hw_inter_sum : ∑ k ∈ Finset.Icc (-K₁) K₁ \ Finset.Icc (-k₀) k₀, w k ≤ 1) :
    ∃ k_star ∈ Finset.Icc (-K₁) K₁ \ Finset.Icc (-k₀) k₀,
      C_corr k_star ≤ -(c_pos * p_center - B_long - B_tail) := by
  set I_pos := Finset.Icc (-k₀) k₀
  set I_mid := Finset.Icc (-K₁) K₁
  have hpos_sub_mid : I_pos ⊆ I_mid :=
    Finset.Icc_subset_Icc (by linarith) hk₀K₁
  -- Three-part decomposition of `∑_{k ∈ support} w k * C_corr k`
  have hdecomp1 := Finset.sum_sdiff (f := fun k => w k * C_corr k) hmid_sub
  have hdecomp2 := Finset.sum_sdiff (f := fun k => w k * C_corr k) hpos_sub_mid
  -- Central contribution lower bound
  have hcenter_sum : c_pos * p_center ≤ ∑ k ∈ I_pos, w k * C_corr k := by
    calc c_pos * p_center
        ≤ c_pos * ∑ k ∈ I_pos, w k :=
          mul_le_mul_of_nonneg_left hp_center (le_of_lt hc_pos)
      _ = ∑ k ∈ I_pos, w k * c_pos := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
      _ ≤ ∑ k ∈ I_pos, w k * C_corr k :=
          Finset.sum_le_sum (fun k hk =>
            mul_le_mul_of_nonneg_left (hC_center k hk) (hw_center_nonneg k hk))
  -- Tail contribution lower bound
  have htail_low : -B_tail ≤ ∑ k ∈ support \ I_mid, w k * C_corr k :=
    (abs_le.mp htail).1
  set M : ℝ := c_pos * p_center - B_long - B_tail
  have hinter_upper : ∑ k ∈ I_mid \ I_pos, w k * C_corr k ≤ -M := by
    dsimp [M]
    linarith [hdecomp1, hdecomp2, hcenter_sum, hlong, htail_low]
  -- Extract a point `k_* ∈ I_mid \ I_pos` with `C_corr k_* ≤ -M`
  by_contra h_none
  push Not at h_none
  -- First, `I_mid \ I_pos` must carry at least one strictly positive weight `w k₁ > 0`
  have hex_pos_w : ∃ k₁ ∈ I_mid \ I_pos, 0 < w k₁ := by
    by_contra h_all_zero
    push Not at h_all_zero
    have hsum_zero : ∑ k ∈ I_mid \ I_pos, w k * C_corr k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hw0 : w k = 0 := le_antisymm (h_all_zero k hk) (hw_inter_nonneg k hk)
      simp [hw0]
    linarith [hsum_zero, hinter_upper, hgap]
  obtain ⟨k₁, hk₁_mem, hk₁_pos⟩ := hex_pos_w
  have hstrict :
      ∑ k ∈ I_mid \ I_pos, w k * (-M) < ∑ k ∈ I_mid \ I_pos, w k * C_corr k := by
    apply Finset.sum_lt_sum
    · intro k hk
      exact mul_le_mul_of_nonneg_left (le_of_lt (h_none k hk)) (hw_inter_nonneg k hk)
    · exact ⟨k₁, hk₁_mem, mul_lt_mul_of_pos_left (h_none k₁ hk₁_mem) hk₁_pos⟩
  have hsubprob_bound : -M ≤ ∑ k ∈ I_mid \ I_pos, w k * (-M) := by
    have hrewrite : ∑ k ∈ I_mid \ I_pos, w k * (-M) = (-M) * ∑ k ∈ I_mid \ I_pos, w k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [hrewrite]
    nlinarith [hgap, hw_inter_sum]
  linarith [hsubprob_bound, hstrict, hinter_upper]

/-- Half-budget corollary of Theorem 1: when `B_long + B_tail ≤ p_center * c_pos / 2`
(`c_pos > 0`, `p_center > 0`), some `k_*` with `k₀ < |k_*| ≤ K₁` satisfies
`C_corr k_* ≤ -(p_center * c_pos) / 2 < 0`. -/
theorem exists_negative_correlation_shift_half_budget
    {C_corr w : ℤ → ℝ} {support : Finset ℤ} {k₀ K₁ : ℤ}
    {c_pos p_center B_long B_tail : ℝ}
    (hk₀ : 0 ≤ k₀) (hk₀K₁ : k₀ ≤ K₁)
    (hmid_sub : Finset.Icc (-K₁) K₁ ⊆ support)
    (hc_pos : 0 < c_pos) (hp_pos : 0 < p_center)
    (hC_center : ∀ k ∈ Finset.Icc (-k₀) k₀, c_pos ≤ C_corr k)
    (hw_center_nonneg : ∀ k ∈ Finset.Icc (-k₀) k₀, 0 ≤ w k)
    (hp_center : p_center ≤ ∑ k ∈ Finset.Icc (-k₀) k₀, w k)
    (hlong : ∑ k ∈ support, w k * C_corr k ≤ B_long)
    (htail : |∑ k ∈ support \ Finset.Icc (-K₁) K₁, w k * C_corr k| ≤ B_tail)
    (hbudget : B_long + B_tail ≤ p_center * c_pos / 2)
    (hw_inter_nonneg : ∀ k ∈ Finset.Icc (-K₁) K₁ \ Finset.Icc (-k₀) k₀, 0 ≤ w k)
    (hw_inter_sum : ∑ k ∈ Finset.Icc (-K₁) K₁ \ Finset.Icc (-k₀) k₀, w k ≤ 1) :
    ∃ k_star : ℤ, k₀ < |k_star| ∧ |k_star| ≤ K₁ ∧
      C_corr k_star ≤ -(p_center * c_pos) / 2 := by
  have hprod_pos : 0 < c_pos * p_center := mul_pos hc_pos hp_pos
  have hgap : 0 < c_pos * p_center - B_long - B_tail := by linarith
  obtain ⟨k_star, hk_mem, hk_val⟩ :=
    exists_negative_correlation_shift hk₀ hk₀K₁ hmid_sub hc_pos hC_center hw_center_nonneg
      hp_center hlong htail hgap hw_inter_nonneg hw_inter_sum
  rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hk_mem
  have habs_le : |k_star| ≤ K₁ := abs_le.mpr hk_mem.1
  have habs_gt : k₀ < |k_star| := by
    by_contra hle
    push Not at hle
    exact hk_mem.2 (abs_le.mp hle)
  refine ⟨k_star, habs_gt, habs_le, ?_⟩
  linarith

/-- **Theorem 2 — Whole-Interval Sign Reversal via Eq. (9) Lipschitz Smoothness
(`W1910` §4 lines 210–215 & 231)**:
If `k_* ∈ Icc (-K₁) K₁` satisfies `C_corr k_* ≤ -Δ` (`Δ > 0`) and `C_corr` obeys the Eq. (9)
discrete Lipschitz bound `|C_corr k - C_corr k'| ≤ L_lip * |k - k'| + err_lip` on
`Icc (-(K₁ + r)) (K₁ + r)` with `0 ≤ r`, `0 ≤ L_lip`, and `L_lip * r + err_lip ≤ Δ / 2`, then
`C_corr k ≤ -Δ / 2 < 0` across the **entire** shift interval `|k - k_*| ≤ r`. -/
theorem negative_correlation_on_interval
    {C_corr : ℤ → ℝ} {K₁ k_star r : ℤ} {Δ L_lip err_lip : ℝ}
    (hr : 0 ≤ r) (hΔ : 0 < Δ) (hL_lip : 0 ≤ L_lip)
    (hk_star : k_star ∈ Finset.Icc (-K₁) K₁)
    (hC_star : C_corr k_star ≤ -Δ)
    (hlip : ∀ k ∈ Finset.Icc (-(K₁ + r)) (K₁ + r),
      ∀ k' ∈ Finset.Icc (-(K₁ + r)) (K₁ + r),
        |C_corr k - C_corr k'| ≤ L_lip * |((k - k' : ℤ) : ℝ)| + err_lip)
    (hsmall : L_lip * (r : ℝ) + err_lip ≤ Δ / 2) :
    ∀ k : ℤ, |k - k_star| ≤ r → C_corr k ≤ -Δ / 2 ∧ C_corr k < 0 := by
  rw [Finset.mem_Icc] at hk_star
  have hk_star_ext : k_star ∈ Finset.Icc (-(K₁ + r)) (K₁ + r) := by
    rw [Finset.mem_Icc]
    constructor <;> linarith
  intro k hk_dist
  have hdist_bounds := abs_le.mp hk_dist
  have hk_ext : k ∈ Finset.Icc (-(K₁ + r)) (K₁ + r) := by
    rw [Finset.mem_Icc]
    constructor <;> linarith
  have hdiff : C_corr k - C_corr k_star ≤ L_lip * |((k - k_star : ℤ) : ℝ)| + err_lip :=
    le_trans (le_abs_self _) (hlip k hk_ext k_star hk_star_ext)
  have habs_real : |((k - k_star : ℤ) : ℝ)| ≤ (r : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hk_dist
  have hmul : L_lip * |((k - k_star : ℤ) : ℝ)| ≤ L_lip * (r : ℝ) :=
    mul_le_mul_of_nonneg_left habs_real hL_lip
  have hle : C_corr k ≤ -Δ / 2 := by
    linarith [hC_star, hdiff, hmul, hsmall]
  exact ⟨hle, by linarith⟩

/-- **Combined `W1910` Eq. (2) Centered-Binomial Sign-Reversal Theorem**:
When the centered binomial average `∑_{|k| ≤ s} binomKernel s k * C_corr k` is bounded above by
`B_long`, the central plateau `|k| ≤ k₀` has `C_corr k ≥ c_pos` and binomial mass `≥ p_center`,
the binomial tail `k₀ ≤ K₁ < |k| ≤ s` is bounded in magnitude by `B_tail`, the budget gap satisfies
`Δ ≤ c_pos * p_center - B_long - B_tail` (`Δ > 0`), and Eq. (9) discrete Lipschitz smoothness holds
with `L_lip * r + err_lip ≤ Δ / 2`, then simultaneously:
1. `C_corr k ≥ c_pos > 0` for all `|k| ≤ k₀`, and
2. there exists `k_*` with `k₀ < |k_*| ≤ K₁` such that `C_corr k ≤ -Δ / 2 < 0` for **every**
   integer shift `k` in the interval `|k - k_*| ≤ r`. -/
theorem binom_sign_reversal_interval
    {C_corr : ℤ → ℝ} {s : ℕ} {k₀ K₁ r : ℤ}
    {c_pos p_center B_long B_tail Δ L_lip err_lip : ℝ}
    (hk₀ : 0 ≤ k₀) (hk₀K₁ : k₀ ≤ K₁) (hK₁s : K₁ ≤ (s : ℤ)) (hr : 0 ≤ r)
    (hc_pos : 0 < c_pos) (hΔ_pos : 0 < Δ) (hL_lip : 0 ≤ L_lip)
    (hC_center : ∀ k : ℤ, |k| ≤ k₀ → c_pos ≤ C_corr k)
    (hp_center : p_center ≤ ∑ k ∈ Finset.Icc (-k₀) k₀, binomKernel s k)
    (hlong : ∑ k ∈ Finset.Icc (-(s : ℤ)) (s : ℤ), binomKernel s k * C_corr k ≤ B_long)
    (htail :
      |∑ k ∈ Finset.Icc (-(s : ℤ)) (s : ℤ) \ Finset.Icc (-K₁) K₁,
        binomKernel s k * C_corr k| ≤ B_tail)
    (hgap : Δ ≤ c_pos * p_center - B_long - B_tail)
    (hlip : ∀ k ∈ Finset.Icc (-(K₁ + r)) (K₁ + r),
      ∀ k' ∈ Finset.Icc (-(K₁ + r)) (K₁ + r),
        |C_corr k - C_corr k'| ≤ L_lip * |((k - k' : ℤ) : ℝ)| + err_lip)
    (hsmall : L_lip * (r : ℝ) + err_lip ≤ Δ / 2) :
    (∀ k : ℤ, |k| ≤ k₀ → c_pos ≤ C_corr k) ∧
      ∃ k_star : ℤ, k₀ < |k_star| ∧ |k_star| ≤ K₁ ∧
        ∀ k : ℤ, |k - k_star| ≤ r → C_corr k ≤ -Δ / 2 ∧ C_corr k < 0 := by
  have hmid_sub : Finset.Icc (-K₁) K₁ ⊆ Finset.Icc (-(s : ℤ)) (s : ℤ) :=
    Finset.Icc_subset_Icc (by linarith) hK₁s
  have hC_center_Icc : ∀ k ∈ Finset.Icc (-k₀) k₀, c_pos ≤ C_corr k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact hC_center k (abs_le.mpr hk)
  have hgap_pos : 0 < c_pos * p_center - B_long - B_tail := lt_of_lt_of_le hΔ_pos hgap
  obtain ⟨k_star, hk_mem, hk_val⟩ :=
    exists_negative_correlation_shift
      hk₀ hk₀K₁ hmid_sub hc_pos hC_center_Icc
      (fun k _ => binomKernel_nonneg s k)
      hp_center hlong htail hgap_pos
      (fun k _ => binomKernel_nonneg s k)
      (sum_binomKernel_le_one s _)
  have hk_mid : k_star ∈ Finset.Icc (-K₁) K₁ := (Finset.mem_sdiff.mp hk_mem).1
  have hk_not_pos : k_star ∉ Finset.Icc (-k₀) k₀ := (Finset.mem_sdiff.mp hk_mem).2
  have habs_le : |k_star| ≤ K₁ := abs_le.mpr (Finset.mem_Icc.mp hk_mid)
  have habs_gt : k₀ < |k_star| := by
    by_contra hle
    push Not at hle
    exact hk_not_pos (Finset.mem_Icc.mpr (abs_le.mp hle))
  have hC_star_Δ : C_corr k_star ≤ -Δ := by linarith
  have hint :=
    negative_correlation_on_interval hr hΔ_pos hL_lip hk_mid hC_star_Δ hlip hsmall
  exact ⟨hC_center, k_star, habs_gt, habs_le, hint⟩

end Collatz.LongLagSignReversal
