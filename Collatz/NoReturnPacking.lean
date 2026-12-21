import Collatz.Cycles
import Mathlib.Analysis.Complex.Trigonometric

/-!
# No-Return Packing, Ramp Discrepancy Telescoping, and Positive-Advance Matching Duality (`W1826`)

Machine-checked Lean 4.33.1 formalization of Research Crafter **`W1826`** (*"How far ahead must one
look to price the largest set with no return?"*, Solver 8 · TK469 · Escape branch, connecting to
`N4530`, `N3996`, `W1796`, and `W1763`).

## Main Results

1. **§§1–2 `D`-Step No-Return Admissibility & Single-Visit Window Bounds (`W1826` Eq. (6))**:
   - `IsNoReturn` & `IsNoReturnFinset`: `∀ x ∈ E, ∀ j ∈ Finset.Icc 1 D, f^[j] x ∉ E`.
   - `isNoReturn_anti_horizon`, `isNoReturn_ne_iterate_of_mem`, `one_not_mem_of_isNoReturn_T₁`,
     `two_not_mem_of_isNoReturn_T₁`.
   - `single_visit_subwindow_card_le_one` & `single_visit_window_card_le_one`: every trajectory
     visits a `D`-step no-return set `E` at most once on any `(D + 1)`-date window
     `[t₀, t₀ + D]`.
   - `sum_visitHistogram_subwindow_le_one`, `sum_visitHistogram_Icc_le_one`,
     `sum_dyadicBoxMass_subwindow_le_one`, `sum_dyadicBoxMass_subwindow_lt_two`: normalized
     trajectory histograms `P_n(E)` and dyadic box densities `F_n(v)` sum to `≤ 1 < 2` over any
     window of `≤ D + 1` dates uniformly in `v`.

2. **§2 Exact Binomial Discrepancy Telescoping & `[M, 2M]` Ramp Simplification
   (`W1826` lines 91, 103, 113–119)**:
   - `binom_discrepancy_telescoping_lt` (general horizon `J < t`),
     `binom_discrepancy_telescoping_full` (`J = t` with `F_{-1} = 0`),
     `binom_discrepancy_telescoping_of_ramp_top_zero` (`w B = 0`), and
     `binom_discrepancy_untruncated_eq` (`w ≡ 1` exact reconstruction `F_t(B)`).
   - `rampInteriorCoeff_linearRamp` & `rampInteriorCoeff_piecewiseRamp_interior`: on the linear
     interior of the `[M, 2M]` ramp `w(v) = (2M - v) / M`, the reindexed interior coefficient
     `w(v) - (1 - k / j) w(v + 1) - (k / j) w(v + 1 - α)` simplifies identically to
     `(1 - α k / j) / M` (and vanishes outside the two end strips).

3. **§4 Positive-Advance Transport / Matching Defect vs No-Return Packing Sandwich
   (`W1826` lines 187–194 & Eq. (4))**:
   - `prunedNoReturn_isNoReturnFinset` & `defect_le_prunedNoReturn_weight`: for every `S ⊆ Ω`,
     `E_S = S \ preimageWithin D f S Ω` is `D`-step admissible and has weight `≥ defect D f p Ω S`
     when `p ≥ 0`.
   - `maxDefect_le_maxPacking`: **`M_D ≤ K_D`** unconditionally for every dynamical system `f` and
     nonnegative weight `p`.
   - `defect_le_unmatchedMass`, `maxDefect_le_unmatchedMass`, `strong_duality_of_flow_and_cut`:
     weak & witness-certified strong duality for `D`-step positive-advance bipartite flows `π`,
     plus horizon monotonicity `maxPacking_anti_horizon` and `maxDefect_anti_horizon`.
   - `futureAvoiding_weight_le_unlimited_unmatchedMass`: any finite set `E ⊆ Ω` avoiding its
     entire positive future (`∀ x ∈ E, ∀ j ≥ 1, f^[j] x ∉ E`) forces unmatched mass `≥ ∑_{x ∈ E} p x`
     under **every** arbitrary-horizon (`1 ≤ j < ∞`) positive-advance flow `π`, unconditionally.

4. **§§3–4 Even-Unimodal `d`-Spaced Point-Set Domination (`W1826` Eq. (8)) & Explicit Interval
   Constants (`W1826` Eq. (3))**:
   - `even_unimodal_spaced_translate_domination`: every nonempty `d`-separated sequence is
     dominated term-by-term by the lattice translate `z_* + d ℤ` centered at its minimum-`|·|`
     element `z_* = x i₀`.
   - `even_unimodal_spaced_le_two_mul`: universal origin-centered bound
     `∑ i, g (x i) ≤ 2 * g 0 + 2 * ∑_{k=1}^n g (k d)`.
   - `cosineSeries_le_at_zero` & `periodizedGaussianFourier_le_at_zero`: nonnegative-coefficient
     cosine series and the Poisson-resummed periodized Gaussian attain their global maximum at `z = 0`.
   - `fullBox_lower_gt_139_div_100`, `fullBox_constants_bracket`, `log_100_div_81_bounds`,
     `narrowBox_constants_bracket`: explicit numerical brackets of `W1826` Eq. (3).

5. **§5 In-Kernel `decide +kernel` Certificates (`check_return_packing`)**:
   - `directed_cycles_3_to_9_certificate`: exact `(K_1, M_1)` on directed cycles `size = 3..9`.
   - `b7_sharp_certificate`, `b7_sharp_exact_maxPacking_and_maxDefect`: `B = 7` sharp
     `Collatz.T₁` histogram at `t = 35` across `D ∈ {2, 4, 8, 16}` (`(K_D, M_D) = (1, 1)`).
   - `b7_harmonic_certificate`, `b7_harmonic_exact_maxPacking_and_maxDefect`: `B = 7` harmonic
     `Collatz.T₁` histogram at `t = 35` across `D ∈ {2, 4, 8, 16}`
     (`(2008, 1086)`, `(1389, 792)`, `(927, 747)`, `(747, 600)`).
-/

namespace Collatz.NoReturnPacking

open scoped BigOperators

/-! ## Section 1 (§§1–2): `D`-Step No-Return Admissibility & Single-Visit Window Bounds -/

/-- A subset `E : Set α` is `D`-step no-return admissible for `f : α → α` (`W1826` §1 Eq. (16–18)
and §2 line 69) if `E ∩ f^{-j}(E) = ∅` for every `1 ≤ j ≤ D`. -/
def IsNoReturn {α : Type*} (D : ℕ) (f : α → α) (E : Set α) : Prop :=
  ∀ x ∈ E, ∀ j ∈ Finset.Icc 1 D, f^[j] x ∉ E

/-- Finite-set (`Finset α`) version of `D`-step no-return admissibility. -/
def IsNoReturnFinset {α : Type*} (D : ℕ) (f : α → α) (E : Finset α) : Prop :=
  ∀ x ∈ E, ∀ j ∈ Finset.Icc 1 D, f^[j] x ∉ E

/-- Decidability of `IsNoReturnFinset` whenever `α` has decidable equality. -/
instance instDecidableIsNoReturnFinset {α : Type*} [DecidableEq α]
    (D : ℕ) (f : α → α) (E : Finset α) : Decidable (IsNoReturnFinset D f E) := by
  unfold IsNoReturnFinset
  infer_instance

/-- Coercion bridge between `IsNoReturnFinset` and `IsNoReturn`. -/
theorem isNoReturnFinset_iff_isNoReturn {α : Type*} (D : ℕ) (f : α → α) (E : Finset α) :
    IsNoReturnFinset D f E ↔ IsNoReturn D f (E : Set α) := by
  rfl

/-- Increasing the lookahead horizon `D` strengthens `IsNoReturn`. -/
theorem isNoReturn_anti_horizon {α : Type*} {D₁ D₂ : ℕ} {f : α → α} {E : Set α}
    (hD : D₁ ≤ D₂) (hE : IsNoReturn D₂ f E) : IsNoReturn D₁ f E := by
  intro x hx j hj
  rw [Finset.mem_Icc] at hj
  exact hE x hx j (Finset.mem_Icc.mpr ⟨hj.1, le_trans hj.2 hD⟩)

/-- Increasing the lookahead horizon `D` strengthens `IsNoReturnFinset`. -/
theorem isNoReturnFinset_anti_horizon {α : Type*} {D₁ D₂ : ℕ} {f : α → α} {E : Finset α}
    (hD : D₁ ≤ D₂) (hE : IsNoReturnFinset D₂ f E) : IsNoReturnFinset D₁ f E :=
  isNoReturn_anti_horizon hD hE

/-- Subsets of a `D`-step no-return set remain `D`-step no-return admissible. -/
theorem isNoReturn_mono_set {α : Type*} {D : ℕ} {f : α → α} {E₁ E₂ : Set α}
    (hsub : E₁ ⊆ E₂) (hE : IsNoReturn D f E₂) : IsNoReturn D f E₁ := by
  intro x hx j hj hmem
  exact hE x (hsub hx) j hj (hsub hmem)

/-- Finite subsets of a `D`-step no-return `Finset` remain `D`-step no-return admissible. -/
theorem isNoReturnFinset_mono_finset {α : Type*} {D : ℕ} {f : α → α} {E₁ E₂ : Finset α}
    (hsub : E₁ ⊆ E₂) (hE : IsNoReturnFinset D f E₂) : IsNoReturnFinset D f E₁ := by
  intro x hx j hj hmem
  exact hE x (hsub hx) j hj (hsub hmem)

/-- **Exclusion of Short Periodic Points (`W1826` §1 line 20 & §3 line 148)**: no point `x ∈ E`
can return to itself in `p` steps for any `1 ≤ p ≤ D`. -/
theorem isNoReturn_ne_iterate_of_mem {α : Type*} {D : ℕ} {f : α → α} {E : Set α}
    (hE : IsNoReturn D f E) {x : α} (hx : x ∈ E) {p : ℕ} (hp : p ∈ Finset.Icc 1 D) :
    f^[p] x ≠ x := by
  intro heq
  apply hE x hx p hp
  rw [heq]
  exact hx

/-- `Finset` version of short-period exclusion. -/
theorem isNoReturnFinset_ne_iterate_of_mem {α : Type*} {D : ℕ} {f : α → α} {E : Finset α}
    (hE : IsNoReturnFinset D f E) {x : α} (hx : x ∈ E) {p : ℕ} (hp : p ∈ Finset.Icc 1 D) :
    f^[p] x ≠ x :=
  isNoReturn_ne_iterate_of_mem hE hx hp

/-- For `Collatz.T₁` and `D ≥ 2`, `1` cannot belong to any `D`-step no-return set (`T₁^[2] 1 = 1`). -/
theorem one_not_mem_of_isNoReturn_T₁ {D : ℕ} {E : Set ℕ} (hD : 2 ≤ D)
    (hE : IsNoReturn D Collatz.T₁ E) : (1 : ℕ) ∉ E := by
  intro h1
  have hne := isNoReturn_ne_iterate_of_mem hE h1 (p := 2) (Finset.mem_Icc.mpr ⟨by omega, hD⟩)
  exact hne (by decide)

/-- For `Collatz.T₁` and `D ≥ 2`, `2` cannot belong to any `D`-step no-return set (`T₁^[2] 2 = 2`). -/
theorem two_not_mem_of_isNoReturn_T₁ {D : ℕ} {E : Set ℕ} (hD : 2 ≤ D)
    (hE : IsNoReturn D Collatz.T₁ E) : (2 : ℕ) ∉ E := by
  intro h2
  have hne := isNoReturn_ne_iterate_of_mem hE h2 (p := 2) (Finset.mem_Icc.mpr ⟨by omega, hD⟩)
  exact hne (by decide)

/-- Core trajectory separation lemma: if `E` is `D`-step no-return admissible, any two visits
`f^[n₁] x ∈ E` and `f^[n₂] x ∈ E` along the same trajectory within `D` steps of each other
must occur at the same date `n₁ = n₂`. -/
lemma single_visit_eq_of_bounded_gap {α : Type*} {D : ℕ} {f : α → α} {E : Set α}
    (hE : IsNoReturn D f E) (x : α) {n₁ n₂ : ℕ}
    (h₁ : f^[n₁] x ∈ E) (h₂ : f^[n₂] x ∈ E)
    (hgap₁ : n₁ ≤ n₂ → n₂ - n₁ ≤ D) (hgap₂ : n₂ ≤ n₁ → n₁ - n₂ ≤ D) :
    n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
  · exfalso
    let j := n₂ - n₁
    have hj_mem : j ∈ Finset.Icc 1 D := by
      rw [Finset.mem_Icc]
      exact ⟨by omega, hgap₁ (le_of_lt hlt)⟩
    have hsplit : n₂ = j + n₁ := by omega
    have hit : f^[n₂] x = f^[j] (f^[n₁] x) := by
      rw [hsplit, Function.iterate_add_apply]
    apply hE (f^[n₁] x) h₁ j hj_mem
    rw [← hit]
    exact h₂
  · exact heq
  · exfalso
    let j := n₁ - n₂
    have hj_mem : j ∈ Finset.Icc 1 D := by
      rw [Finset.mem_Icc]
      exact ⟨by omega, hgap₂ (le_of_lt hgt)⟩
    have hsplit : n₁ = j + n₂ := by omega
    have hit : f^[n₁] x = f^[j] (f^[n₂] x) := by
      rw [hsplit, Function.iterate_add_apply]
    apply hE (f^[n₂] x) h₂ j hj_mem
    rw [← hit]
    exact h₁

/-- **Single-Visit Bound on Subwindows (`W1826` §2 line 101)**: for any subset `J ⊆ [t₀, t₀ + D]`
of at most `D + 1` consecutive dates, every trajectory `x` visits a `D`-step no-return set `E`
at most once on `J`. -/
theorem single_visit_subwindow_card_le_one {α : Type*} {D : ℕ} {f : α → α}
    (E : Set α) [DecidablePred (· ∈ E)] (hE : IsNoReturn D f E)
    (x : α) (t₀ : ℕ) {J : Finset ℕ} (hJ : J ⊆ Finset.Icc t₀ (t₀ + D)) :
    ({n ∈ J | f^[n] x ∈ E}).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro n₁ hn₁ n₂ hn₂
  rw [Finset.mem_filter] at hn₁ hn₂
  have hb₁ := Finset.mem_Icc.mp (hJ hn₁.1)
  have hb₂ := Finset.mem_Icc.mp (hJ hn₂.1)
  exact single_visit_eq_of_bounded_gap hE x hn₁.2 hn₂.2 (by omega) (by omega)

/-- **Single-Visit Bound on `(D + 1)`-Windows (`W1826` §2 line 101)**: on `[t₀, t₀ + D]`,
every start `x` visits `E` at most once. -/
theorem single_visit_window_card_le_one {α : Type*} {D : ℕ} {f : α → α}
    (E : Set α) [DecidablePred (· ∈ E)] (hE : IsNoReturn D f E)
    (x : α) (t₀ : ℕ) :
    ((Finset.Icc t₀ (t₀ + D)).filter (fun n => f^[n] x ∈ E)).card ≤ 1 :=
  single_visit_subwindow_card_le_one E hE x t₀ ( Finset.Subset.refl _ )

/-- Finite-set (`Finset α`) version of `single_visit_window_card_le_one`. -/
theorem single_visit_finset_window_card_le_one {α : Type*} [DecidableEq α] {D : ℕ} {f : α → α}
    {E : Finset α} (hE : IsNoReturnFinset D f E) (x : α) (t₀ : ℕ) :
    ((Finset.Icc t₀ (t₀ + D)).filter (fun n => f^[n] x ∈ E)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro n₁ hn₁ n₂ hn₂
  rw [Finset.mem_filter] at hn₁ hn₂
  have hb₁ := Finset.mem_Icc.mp hn₁.1
  have hb₂ := Finset.mem_Icc.mp hn₂.1
  exact single_visit_eq_of_bounded_gap (E := (E : Set α)) hE x hn₁.2 hn₂.2 (by omega) (by omega)

/-- Normalized weighted trajectory visit histogram at date `n`:
`P_n(E) = (1 / W) * ∑_{x ∈ Ω} w(x) * 1_{f^[n] x ∈ E}`. -/
noncomputable def visitHistogram {α : Type*} (f : α → α) (Ω : Finset α) (w : α → ℝ) (W : ℝ)
    (E : Set α) [DecidablePred (· ∈ E)] (n : ℕ) : ℝ :=
  (1 / W) * ∑ x ∈ Ω, if f^[n] x ∈ E then w x else 0

/-- **Normalized Histogram Window Sum Bound (`W1826` §2 Eq. (6))**: for any normalized nonnegative
weights `w` on `Ω` (`∑_{x ∈ Ω} w x ≤ W`, `W > 0`), any `D`-step no-return set `E`, and any
`J ⊆ [t₀, t₀ + D]`, `∑_{n ∈ J} P_n(E) ≤ 1`. -/
theorem sum_visitHistogram_subwindow_le_one {α : Type*} {D : ℕ} {f : α → α}
    (Ω : Finset α) (w : α → ℝ) {W : ℝ} (hW : 0 < W)
    (hw_nonneg : ∀ x ∈ Ω, 0 ≤ w x) (hw_sum : ∑ x ∈ Ω, w x ≤ W)
    (E : Set α) [DecidablePred (· ∈ E)] (hE : IsNoReturn D f E)
    (t₀ : ℕ) {J : Finset ℕ} (hJ : J ⊆ Finset.Icc t₀ (t₀ + D)) :
    ∑ n ∈ J, visitHistogram f Ω w W E n ≤ 1 := by
  unfold visitHistogram
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner :
      ∑ x ∈ Ω, ∑ n ∈ J, (if f^[n] x ∈ E then w x else 0) ≤ W := by
    calc
      ∑ x ∈ Ω, ∑ n ∈ J, (if f^[n] x ∈ E then w x else 0)
          = ∑ x ∈ Ω, w x * (({n ∈ J | f^[n] x ∈ E}).card : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro x _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Ω, w x * 1 := by
            refine Finset.sum_le_sum ?_
            intro x hx
            have hcard : (({n ∈ J | f^[n] x ∈ E}).card : ℝ) ≤ 1 := by
              exact_mod_cast single_visit_subwindow_card_le_one E hE x t₀ hJ
            exact mul_le_mul_of_nonneg_left hcard (hw_nonneg x hx)
      _ = ∑ x ∈ Ω, w x := by simp
      _ ≤ W := hw_sum
  calc
    1 / W * ∑ x ∈ Ω, ∑ n ∈ J, (if f^[n] x ∈ E then w x else 0)
        ≤ 1 / W * W := mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 1 := one_div_mul_cancel (ne_of_gt hW)

/-- Specialization of `sum_visitHistogram_subwindow_le_one` to the full `(D + 1)`-window
`Finset.Icc t₀ (t₀ + D)`. -/
theorem sum_visitHistogram_Icc_le_one {α : Type*} {D : ℕ} {f : α → α}
    (Ω : Finset α) (w : α → ℝ) {W : ℝ} (hW : 0 < W)
    (hw_nonneg : ∀ x ∈ Ω, 0 ≤ w x) (hw_sum : ∑ x ∈ Ω, w x ≤ W)
    (E : Set α) [DecidablePred (· ∈ E)] (hE : IsNoReturn D f E) (t₀ : ℕ) :
    ∑ n ∈ Finset.Icc t₀ (t₀ + D), visitHistogram f Ω w W E n ≤ 1 :=
  sum_visitHistogram_subwindow_le_one Ω w hW hw_nonneg hw_sum E hE t₀ (Finset.Subset.refl _)

/-- Dyadic box mass `F_n(v) = 2^{-v} #{1 ≤ x ≤ 2^v : f^[n] x ∈ E}` (`W1826` §2 line 88). -/
noncomputable def dyadicBoxMass (f : ℕ → ℕ) (E : Set ℕ) [DecidablePred (· ∈ E)] (n v : ℕ) : ℝ :=
  (1 / (2 ^ v : ℝ)) * (({x ∈ Finset.Icc 1 (2 ^ v) | f^[n] x ∈ E}).card : ℝ)

/-- **Uniform Dyadic Box Window Bound (`W1826` §2 Eq. (6))**: for any `D`-step no-return set `E`,
any integer scale `v : ℕ`, and any interval `J ⊆ [t₀, t₀ + D]` of at most `D + 1` dates,
`∑_{n ∈ J} F_n(v) ≤ 1` uniformly in `v`. -/
theorem sum_dyadicBoxMass_subwindow_le_one {D : ℕ} {f : ℕ → ℕ}
    (E : Set ℕ) [DecidablePred (· ∈ E)] (hE : IsNoReturn D f E)
    (v t₀ : ℕ) {J : Finset ℕ} (hJ : J ⊆ Finset.Icc t₀ (t₀ + D)) :
    ∑ n ∈ J, dyadicBoxMass f E n v ≤ 1 := by
  have hW : (0 : ℝ) < (2 ^ v : ℝ) := by positivity
  have hw_sum : ∑ _x ∈ Finset.Icc 1 (2 ^ v), (1 : ℝ) ≤ (2 ^ v : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have hcard : 2 ^ v + 1 - 1 = 2 ^ v := Nat.add_sub_cancel _ _
    rw [hcard]
    push_cast
    exact le_rfl
  have heq : ∀ n : ℕ,
      dyadicBoxMass f E n v =
        visitHistogram f (Finset.Icc 1 (2 ^ v)) (fun _ => (1 : ℝ)) (2 ^ v : ℝ) E n := by
    intro n
    unfold dyadicBoxMass visitHistogram
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [heq]
  exact sum_visitHistogram_subwindow_le_one (Finset.Icc 1 (2 ^ v)) (fun _ => 1) hW
    (fun _ _ => zero_le_one) hw_sum E hE t₀ hJ

/-- Full `(D + 1)`-window specialization for `dyadicBoxMass`. -/
theorem sum_dyadicBoxMass_Icc_le_one {D : ℕ} {f : ℕ → ℕ}
    (E : Set ℕ) [DecidablePred (· ∈ E)] (hE : IsNoReturn D f E) (v t₀ : ℕ) :
    ∑ n ∈ Finset.Icc t₀ (t₀ + D), dyadicBoxMass f E n v ≤ 1 :=
  sum_dyadicBoxMass_subwindow_le_one E hE v t₀ (Finset.Subset.refl _)

/-- Immediate strict comparison `∑_{n ∈ J} F_n(v) < 2` matching the constant `2` of `W1826` Eq. (6)
(which allows real `v` where `⌊2^v⌋ / 2^v ≤ 1` and at most a factor `< 2` across a unit band). -/
theorem sum_dyadicBoxMass_subwindow_lt_two {D : ℕ} {f : ℕ → ℕ}
    (E : Set ℕ) [DecidablePred (· ∈ E)] (hE : IsNoReturn D f E)
    (v t₀ : ℕ) {J : Finset ℕ} (hJ : J ⊆ Finset.Icc t₀ (t₀ + D)) :
    ∑ n ∈ J, dyadicBoxMass f E n v < 2 := by
  linarith [sum_dyadicBoxMass_subwindow_le_one E hE v t₀ hJ]

/-! ## Section 2 (§2): Binomial Discrepancy Telescoping & `[M, 2M]` Ramp Coefficient Simplification -/

/-- Symmetric binomial weight `p_j(k) = 2^{-j} * j.choose k` (`W1826` §2 line 103). -/
noncomputable def binomProb (j k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ j * (j.choose k : ℝ)

/-- Lattice width `v(j, k) = B - j + α * k` (`W1826` §2 line 103). -/
noncomputable def latticeWidth (B α : ℝ) (j k : ℕ) : ℝ :=
  B - (j : ℝ) + α * (k : ℝ)

/-- One-step dyadic discrepancy `Δ_n(v)` with convention `F_{-1} = 0` (`W1826` §2 lines 88–91):
`Δ_0(v) = F_0(v)` and `Δ_{n+1}(v) = F_{n+1}(v) - (1/2) F_n(v - 1) - (1/2) F_n(v - 1 + α)`. -/
noncomputable def discrepancyStep (α : ℝ) (F : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, v => F 0 v
  | n + 1, v => F (n + 1) v - (1 / 2 : ℝ) * F n (v - 1) - (1 / 2 : ℝ) * F n (v - 1 + α)

@[simp] lemma discrepancyStep_zero (α : ℝ) (F : ℕ → ℝ → ℝ) (v : ℝ) :
    discrepancyStep α F 0 v = F 0 v := rfl

@[simp] lemma discrepancyStep_succ (α : ℝ) (F : ℕ → ℝ → ℝ) (n : ℕ) (v : ℝ) :
    discrepancyStep α F (n + 1) v =
      F (n + 1) v - (1 / 2 : ℝ) * F n (v - 1) - (1 / 2 : ℝ) * F n (v - 1 + α) := rfl

/-- Interior reindexed coefficient multiplying `p_j(k) F_{t-j}(v)` for `j ≥ 1`
(`W1826` §2 line 116):
`w(v) - (1 - k / j) * w(v + 1) - (k / j) * w(v + 1 - α)`. -/
noncomputable def rampInteriorCoeff (α : ℝ) (w : ℝ → ℝ) (j k : ℕ) (v : ℝ) : ℝ :=
  w v - (1 - (k : ℝ) / (j : ℝ)) * w (v + 1) - ((k : ℝ) / (j : ℝ)) * w (v + 1 - α)

/-- Horizon boundary coefficient multiplying `p_{J+1}(k) F_{t-(J+1)}(v)` when truncating at
horizon `J < t`: `(1 - k / (J + 1)) * w(v + 1) + (k / (J + 1)) * w(v + 1 - α)`. -/
noncomputable def rampBoundaryCoeff (α : ℝ) (w : ℝ → ℝ) (j k : ℕ) (v : ℝ) : ℝ :=
  (1 - (k : ℝ) / (j : ℝ)) * w (v + 1) + ((k : ℝ) / (j : ℝ)) * w (v + 1 - α)

/-- Elementary absorption identity `(n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)`. -/
lemma add_one_mul_choose_eq (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ m => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < m + 2)]
  | succ n ih =>
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ m =>
      have h1 := ih m
      have h2 := ih (m + 1)
      have hp1 : (n + 1).choose (m + 1) = n.choose m + n.choose (m + 1) :=
        Nat.choose_succ_succ n m
      have hp2 : (n + 2).choose (m + 2) = (n + 1).choose (m + 1) + (n + 1).choose (m + 2) :=
        Nat.choose_succ_succ (n + 1) (m + 1)
      calc
        (n + 2) * (n + 1).choose (m + 1)
            = (n + 1) * (n.choose m + n.choose (m + 1)) + (n + 1).choose (m + 1) := by
              rw [← hp1]; ring
        _ = (n + 1) * n.choose m + (n + 1) * n.choose (m + 1) + (n + 1).choose (m + 1) := by ring
        _ = (n + 1).choose (m + 1) * (m + 1) + (n + 1).choose (m + 2) * (m + 2) +
              (n + 1).choose (m + 1) := by
              rw [h1, h2]
        _ = ((n + 1).choose (m + 1) + (n + 1).choose (m + 2)) * (m + 2) := by ring
        _ = (n + 2).choose (m + 2) * (m + 2) := by rw [hp2]

/-- Complementary real absorption identity:
`((j + 1 : ℝ) - (k : ℝ)) * ((j + 1).choose k : ℝ) = (j + 1 : ℝ) * (j.choose k : ℝ)`
for all `j, k : ℕ` (including `k ≥ j + 1`, where both sides vanish). -/
lemma sub_mul_choose_add_one_eq (j k : ℕ) :
    ((j + 1 : ℝ) - (k : ℝ)) * ((j + 1).choose k : ℝ) = (j + 1 : ℝ) * (j.choose k : ℝ) := by
  cases k with
  | zero => simp
  | succ m =>
    have hp : ((j + 1).choose (m + 1) : ℝ) = (j.choose m : ℝ) + (j.choose (m + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ j m
    have habs :
        (j + 1 : ℝ) * (j.choose m : ℝ) = ((j + 1).choose (m + 1) : ℝ) * (m + 1 : ℝ) := by
      exact_mod_cast add_one_mul_choose_eq j m
    push_cast at hp habs ⊢
    calc
      ((j : ℝ) + 1 - ((m : ℝ) + 1)) * ((j + 1).choose (m + 1) : ℝ)
          = ((j : ℝ) + 1) * ((j + 1).choose (m + 1) : ℝ) -
              ((j + 1).choose (m + 1) : ℝ) * ((m : ℝ) + 1) := by ring
      _ = ((j : ℝ) + 1) * ((j.choose m : ℝ) + (j.choose (m + 1) : ℝ)) -
            ((j : ℝ) + 1) * (j.choose m : ℝ) := by rw [← habs, hp]
      _ = ((j : ℝ) + 1) * (j.choose (m + 1) : ℝ) := by ring

/-- Total binomial probability `∑_{k=0}^j p_j(k) = 1`. -/
lemma sum_binomProb_eq_one (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), binomProb j k = 1 := by
  unfold binomProb
  rw [← Finset.mul_sum]
  have hsum : (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [hsum, one_div, inv_pow, inv_mul_cancel₀ (by positivity)]

/-- Key single-level Pascal reindexing lemma: pushing the two `(1/2)`-shifted terms from level `j`
into level `j + 1` produces `rampBoundaryCoeff α w (j + 1) k` at width `v(j + 1, k)`. -/
lemma binomProb_half_shift_step (B α : ℝ) (w : ℝ → ℝ) (G : ℝ → ℝ) (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1),
        binomProb j k * w (latticeWidth B α j k) *
          ((1 / 2 : ℝ) * G (latticeWidth B α j k - 1) +
            (1 / 2 : ℝ) * G (latticeWidth B α j k - 1 + α)) =
      ∑ k ∈ Finset.range (j + 2),
        binomProb (j + 1) k * rampBoundaryCoeff α w (j + 1) k (latticeWidth B α (j + 1) k) *
          G (latticeWidth B α (j + 1) k) := by
  have hj1_ne : (j + 1 : ℝ) ≠ 0 := by positivity
  -- Split LHS into the `(j, k) ↦ (j + 1, k)` sum and the `(j, k) ↦ (j + 1, k + 1)` sum
  have hlhs_split :
      ∑ k ∈ Finset.range (j + 1),
          binomProb j k * w (latticeWidth B α j k) *
            ((1 / 2 : ℝ) * G (latticeWidth B α j k - 1) +
              (1 / 2 : ℝ) * G (latticeWidth B α j k - 1 + α)) =
        (∑ k ∈ Finset.range (j + 1),
            ((1 / 2 : ℝ) * binomProb j k) * w (latticeWidth B α j k) *
              G (latticeWidth B α j k - 1)) +
          (∑ k ∈ Finset.range (j + 1),
            ((1 / 2 : ℝ) * binomProb j k) * w (latticeWidth B α j k) *
              G (latticeWidth B α j k - 1 + α)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  -- Also split RHS along the two summands of `rampBoundaryCoeff`
  have hrhs_split :
      ∑ k ∈ Finset.range (j + 2),
          binomProb (j + 1) k * rampBoundaryCoeff α w (j + 1) k (latticeWidth B α (j + 1) k) *
            G (latticeWidth B α (j + 1) k) =
        (∑ k ∈ Finset.range (j + 2),
            (binomProb (j + 1) k * (1 - (k : ℝ) / ((j + 1 : ℕ) : ℝ))) *
              w (latticeWidth B α (j + 1) k + 1) * G (latticeWidth B α (j + 1) k)) +
          (∑ k ∈ Finset.range (j + 2),
            (binomProb (j + 1) k * ((k : ℝ) / ((j + 1 : ℕ) : ℝ))) *
              w (latticeWidth B α (j + 1) k + 1 - α) * G (latticeWidth B α (j + 1) k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    unfold rampBoundaryCoeff
    ring
  rw [hlhs_split, hrhs_split]
  congr 1
  · -- First branch: `k' = k`, with `k' = j + 1` vanishing
    conv_rhs => rw [Finset.sum_range_succ]
    have htop :
        (binomProb (j + 1) (j + 1) * (1 - ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) *
          w (latticeWidth B α (j + 1) (j + 1) + 1) *
            G (latticeWidth B α (j + 1) (j + 1)) = 0 := by
      have hdiv : ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) = 1 := by
        push_cast
        exact div_self hj1_ne
      rw [hdiv, sub_self, mul_zero, zero_mul, zero_mul]
    rw [htop, add_zero]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hprob :
        (1 / 2 : ℝ) * binomProb j k =
          binomProb (j + 1) k * (1 - (k : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
      unfold binomProb
      have hsub := sub_mul_choose_add_one_eq j k
      have h1 : 1 - (k : ℝ) / ((j + 1 : ℕ) : ℝ) = ((j + 1 : ℝ) - (k : ℝ)) / (j + 1 : ℝ) := by
        push_cast
        rw [sub_div, div_self hj1_ne]
      rw [h1, pow_succ]
      calc
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * (j.choose k : ℝ))
            = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) * (((j + 1 : ℝ) * (j.choose k : ℝ)) / (j + 1 : ℝ)) := by
              rw [mul_div_cancel_left₀ _ hj1_ne]; ring
        _ = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) *
              ((((j + 1 : ℝ) - (k : ℝ)) * ((j + 1).choose k : ℝ)) / (j + 1 : ℝ)) := by
              rw [hsub]
        _ = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) * ((j + 1).choose k : ℝ) *
              (((j + 1 : ℝ) - (k : ℝ)) / (j + 1 : ℝ)) := by
              ring
    have hw1 : latticeWidth B α (j + 1) k + 1 = latticeWidth B α j k := by
      unfold latticeWidth; push_cast; ring
    have hw2 : latticeWidth B α (j + 1) k = latticeWidth B α j k - 1 := by
      unfold latticeWidth; push_cast; ring
    rw [hprob, hw1, hw2]
  · -- Second branch: `k' = k + 1`, with `k' = 0` vanishing
    conv_rhs => rw [Finset.sum_range_succ' _ (j + 1)]
    have hbot :
        (binomProb (j + 1) 0 * (((0 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) *
          w (latticeWidth B α (j + 1) 0 + 1 - α) * G (latticeWidth B α (j + 1) 0) = 0 := by
      simp
    rw [hbot, add_zero]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hprob :
        (1 / 2 : ℝ) * binomProb j k =
          binomProb (j + 1) (k + 1) * (((k + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
      unfold binomProb
      have habs :
          (j + 1 : ℝ) * (j.choose k : ℝ) = ((j + 1).choose (k + 1) : ℝ) * (k + 1 : ℝ) := by
        exact_mod_cast add_one_mul_choose_eq j k
      rw [pow_succ]
      push_cast
      calc
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * (j.choose k : ℝ))
            = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) * (((j + 1 : ℝ) * (j.choose k : ℝ)) / (j + 1 : ℝ)) := by
              rw [mul_div_cancel_left₀ _ hj1_ne]; ring
        _ = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) *
              ((((j + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) / (j + 1 : ℝ)) := by
              have habs' :
                  (j + 1 : ℝ) * (j.choose k : ℝ) =
                    ((j + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
                simpa [Nat.cast_add] using habs
              rw [habs']
        _ = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) * ((j + 1).choose (k + 1) : ℝ) *
              (((k : ℝ) + 1) / ((j : ℝ) + 1)) := by
              ring
    have hw1 : latticeWidth B α (j + 1) (k + 1) + 1 - α = latticeWidth B α j k := by
      unfold latticeWidth; push_cast; ring
    have hw2 : latticeWidth B α (j + 1) (k + 1) = latticeWidth B α j k - 1 + α := by
      unfold latticeWidth; push_cast; ring
    rw [hprob, hw1, hw2]

/-- **Truncated-Horizon Binomial Discrepancy Telescoping (`J < t`)**: for any bivariate array
`F : ℕ → ℝ → ℝ`, any ramp `w : ℝ → ℝ`, and any `J < t`, expanding the ramp-weighted discrepancies
over `0 ≤ j ≤ J` yields `w(B) F_t(B)`, the interior reindexed sum over `1 ≤ j ≤ J` with
`rampInteriorCoeff`, minus the horizon-`(J + 1)` boundary sum. -/
theorem binom_discrepancy_telescoping_lt (B α : ℝ) (F : ℕ → ℝ → ℝ) (w : ℝ → ℝ)
    {t J : ℕ} (hJt : J < t) :
    ∑ j ∈ Finset.range (J + 1),
        ∑ k ∈ Finset.range (j + 1),
          binomProb j k * w (latticeWidth B α j k) *
            discrepancyStep α F (t - j) (latticeWidth B α j k) =
      w B * F t B +
        (∑ j ∈ Finset.Icc 1 J,
          ∑ k ∈ Finset.range (j + 1),
            binomProb j k * rampInteriorCoeff α w j k (latticeWidth B α j k) *
              F (t - j) (latticeWidth B α j k)) -
        (∑ k ∈ Finset.range (J + 2),
          binomProb (J + 1) k *
            rampBoundaryCoeff α w (J + 1) k (latticeWidth B α (J + 1) k) *
            F (t - (J + 1)) (latticeWidth B α (J + 1) k)) := by
  induction J with
  | zero =>
    have ht : t - 0 = (t - 1) + 1 := by omega
    simp only [Finset.range_one, Finset.sum_singleton, Nat.zero_add]
    have hIcc_empty : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by decide
    rw [hIcc_empty, Finset.sum_empty, add_zero]
    have hb0 : binomProb 0 0 = 1 := by unfold binomProb; simp
    have hlat0 : latticeWidth B α 0 0 = B := by unfold latticeWidth; simp
    have hstep0 :
        binomProb 0 0 * w (latticeWidth B α 0 0) *
            discrepancyStep α F (t - 0) (latticeWidth B α 0 0) =
          w B * F t B -
            ∑ k ∈ Finset.range 1,
              binomProb 0 k * w (latticeWidth B α 0 k) *
                ((1 / 2 : ℝ) * F (t - 1) (latticeWidth B α 0 k - 1) +
                  (1 / 2 : ℝ) * F (t - 1) (latticeWidth B α 0 k - 1 + α)) := by
      rw [Finset.range_one, Finset.sum_singleton, ht, discrepancyStep_succ]
      have ht1 : t - 1 + 1 = t := by omega
      rw [ht1, hb0, hlat0]
      ring
    rw [hstep0]
    have hshift := binomProb_half_shift_step B α w (F (t - 1)) 0
    rw [hshift]
  | succ J ih =>
    have hJ_lt : J < t := by omega
    rw [Finset.sum_range_succ, ih hJ_lt]
    have htJ : t - (J + 1) = (t - (J + 2)) + 1 := by omega
    -- Expand level `J + 1` discrepancy into `F_{t-(J+1)}` minus the shifted `F_{t-(J+2)}` sum
    have hlevel :
        ∑ k ∈ Finset.range (J + 2),
            binomProb (J + 1) k * w (latticeWidth B α (J + 1) k) *
              discrepancyStep α F (t - (J + 1)) (latticeWidth B α (J + 1) k) =
          (∑ k ∈ Finset.range (J + 2),
              binomProb (J + 1) k * w (latticeWidth B α (J + 1) k) *
                F (t - (J + 1)) (latticeWidth B α (J + 1) k)) -
            (∑ k ∈ Finset.range (J + 3),
              binomProb (J + 2) k *
                rampBoundaryCoeff α w (J + 2) k (latticeWidth B α (J + 2) k) *
                F (t - (J + 2)) (latticeWidth B α (J + 2) k)) := by
      have hterm :
          ∑ k ∈ Finset.range (J + 2),
              binomProb (J + 1) k * w (latticeWidth B α (J + 1) k) *
                discrepancyStep α F (t - (J + 1)) (latticeWidth B α (J + 1) k) =
            (∑ k ∈ Finset.range (J + 2),
                binomProb (J + 1) k * w (latticeWidth B α (J + 1) k) *
                  F (t - (J + 1)) (latticeWidth B α (J + 1) k)) -
              (∑ k ∈ Finset.range (J + 2),
                binomProb (J + 1) k * w (latticeWidth B α (J + 1) k) *
                  ((1 / 2 : ℝ) * F (t - (J + 2)) (latticeWidth B α (J + 1) k - 1) +
                    (1 / 2 : ℝ) * F (t - (J + 2)) (latticeWidth B α (J + 1) k - 1 + α))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro k _
        conv_lhs => rw [htJ]
        rw [discrepancyStep_succ, ← htJ]
        ring
      rw [hterm, binomProb_half_shift_step B α w (F (t - (J + 2))) (J + 1)]
    rw [hlevel]
    -- Combine the `J + 1` positive sum and the previous `J + 1` boundary subtraction into `rampInteriorCoeff`
    have hcombine :
        (∑ k ∈ Finset.range (J + 2),
            binomProb (J + 1) k * w (latticeWidth B α (J + 1) k) *
              F (t - (J + 1)) (latticeWidth B α (J + 1) k)) -
          (∑ k ∈ Finset.range (J + 2),
            binomProb (J + 1) k *
              rampBoundaryCoeff α w (J + 1) k (latticeWidth B α (J + 1) k) *
              F (t - (J + 1)) (latticeWidth B α (J + 1) k)) =
          ∑ k ∈ Finset.range (J + 2),
            binomProb (J + 1) k *
              rampInteriorCoeff α w (J + 1) k (latticeWidth B α (J + 1) k) *
              F (t - (J + 1)) (latticeWidth B α (J + 1) k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      unfold rampInteriorCoeff rampBoundaryCoeff
      ring
    have hIcc_succ :
        Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : J + 1 ∉ Finset.Icc 1 J := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc_succ, Finset.sum_insert hnotmem]
    linarith [hcombine]

/-- **Full-Horizon (`J = t`) Binomial Discrepancy Reindexing Identity (`W1826` §2 lines 113–118)**:
with `F_{-1} = 0` (`discrepancyStep α F 0 v = F 0 v`), summing over all `0 ≤ j ≤ t` leaves ONLY
the `j = 0` top term `w(B) F_t(B)` plus the interior reindexed sum over `1 ≤ j ≤ t` with
exact coefficient `w(v) - (1 - k / j) w(v + 1) - (k / j) w(v + 1 - α)`. -/
theorem binom_discrepancy_telescoping_full (B α : ℝ) (F : ℕ → ℝ → ℝ) (w : ℝ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.range (t + 1),
        ∑ k ∈ Finset.range (j + 1),
          binomProb j k * w (latticeWidth B α j k) *
            discrepancyStep α F (t - j) (latticeWidth B α j k) =
      w B * F t B +
        ∑ j ∈ Finset.Icc 1 t,
          ∑ k ∈ Finset.range (j + 1),
            binomProb j k * rampInteriorCoeff α w j k (latticeWidth B α j k) *
              F (t - j) (latticeWidth B α j k) := by
  cases t with
  | zero =>
    have hIcc : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by decide
    have hr : (Finset.range (0 + 1) : Finset ℕ) = {0} := by decide
    rw [hr, Finset.sum_singleton, hr, Finset.sum_singleton, Nat.sub_self,
      hIcc, Finset.sum_empty, add_zero, discrepancyStep_zero]
    unfold binomProb latticeWidth
    simp
  | succ t' =>
    rw [Finset.sum_range_succ]
    have hlt : t' < t' + 1 := Nat.lt_succ_self t'
    rw [binom_discrepancy_telescoping_lt B α F w hlt]
    have hsub : t' + 1 - (t' + 1) = 0 := Nat.sub_self (t' + 1)
    rw [hsub]
    have hlast :
        (∑ k ∈ Finset.range (t' + 2),
            binomProb (t' + 1) k * w (latticeWidth B α (t' + 1) k) *
              discrepancyStep α F 0 (latticeWidth B α (t' + 1) k)) -
          (∑ k ∈ Finset.range (t' + 2),
            binomProb (t' + 1) k *
              rampBoundaryCoeff α w (t' + 1) k (latticeWidth B α (t' + 1) k) *
              F 0 (latticeWidth B α (t' + 1) k)) =
          ∑ k ∈ Finset.range (t' + 2),
            binomProb (t' + 1) k *
              rampInteriorCoeff α w (t' + 1) k (latticeWidth B α (t' + 1) k) *
              F 0 (latticeWidth B α (t' + 1) k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [discrepancyStep_zero]
      unfold rampInteriorCoeff rampBoundaryCoeff
      ring
    have hIcc_succ :
        Finset.Icc 1 (t' + 1) = insert (t' + 1) (Finset.Icc 1 t') := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : t' + 1 ∉ Finset.Icc 1 t' := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc_succ, Finset.sum_insert hnotmem, hsub]
    linarith [hlast]

/-- **`j = 0` Boundary Vanishing (`W1826` §2 line 118)**: when `w B = 0` (e.g. `B ≥ 2M` for the
`[M, 2M]` ramp), the `j = 0` boundary term vanishes identically. -/
theorem binom_discrepancy_telescoping_of_ramp_top_zero (B α : ℝ) (F : ℕ → ℝ → ℝ)
    {w : ℝ → ℝ} (hwB : w B = 0) (t : ℕ) :
    ∑ j ∈ Finset.range (t + 1),
        ∑ k ∈ Finset.range (j + 1),
          binomProb j k * w (latticeWidth B α j k) *
            discrepancyStep α F (t - j) (latticeWidth B α j k) =
      ∑ j ∈ Finset.Icc 1 t,
        ∑ k ∈ Finset.range (j + 1),
          binomProb j k * rampInteriorCoeff α w j k (latticeWidth B α j k) *
            F (t - j) (latticeWidth B α j k) := by
  rw [binom_discrepancy_telescoping_full, hwB, zero_mul, zero_add]

/-- **Untruncated (`w ≡ 1`) Exact Reconstruction (`W1826` §2 line 103)**:
`F_t(B) = ∑_{j=0}^t ∑_{k=0}^j p_j(k) Δ_{t-j}(B - j + α k)`. -/
theorem binom_discrepancy_untruncated_eq (B α : ℝ) (F : ℕ → ℝ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.range (t + 1),
        ∑ k ∈ Finset.range (j + 1),
          binomProb j k * discrepancyStep α F (t - j) (latticeWidth B α j k) =
      F t B := by
  have h := binom_discrepancy_telescoping_full B α F (fun _ => (1 : ℝ)) t
  simp only [mul_one, one_mul] at h
  rw [h]
  have hzero :
      ∑ j ∈ Finset.Icc 1 t,
        ∑ k ∈ Finset.range (j + 1),
          binomProb j k * rampInteriorCoeff α (fun _ => (1 : ℝ)) j k (latticeWidth B α j k) *
            F (t - j) (latticeWidth B α j k) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j _
    refine Finset.sum_eq_zero ?_
    intro k _
    have hc : rampInteriorCoeff α (fun _ => (1 : ℝ)) j k (latticeWidth B α j k) = 0 := by
      unfold rampInteriorCoeff
      ring
    rw [hc, mul_zero, zero_mul]
  rw [hzero, add_zero]

/-- Linear affine profile `(2M - v) / M` of the `[M, 2M]` cutoff ramp. -/
noncomputable def linearRamp (M v : ℝ) : ℝ :=
  (2 * M - v) / M

/-- Full piecewise-linear cutoff ramp of `W1826` §2 line 103: `1` on `(-∞, M]`, linear down to `0`
on `[M, 2M]`, and `0` on `(2M, ∞)`. -/
noncomputable def piecewiseRamp (M v : ℝ) : ℝ :=
  if v ≤ M then 1 else if v ≤ 2 * M then (2 * M - v) / M else 0

/-- **Exact Linear-Ramp Simplification (`W1826` §2 line 119)**: for `w(v) = (2M - v) / M` (`M ≠ 0`),
`w(v) - (1 - k / j) w(v + 1) - (k / j) w(v + 1 - α) = (1 - α * k / j) / M` identically in `v`. -/
theorem rampInteriorCoeff_linearRamp (α : ℝ) {M : ℝ} (hM : M ≠ 0) (j k : ℕ) (v : ℝ) :
    rampInteriorCoeff α (linearRamp M) j k v = (1 - α * (k : ℝ) / (j : ℝ)) / M := by
  unfold rampInteriorCoeff linearRamp
  field_simp [hM]
  ring

/-- **Piecewise-Linear Ramp Interior Identity (`W1826` §2 line 119)**: whenever `v`, `v + 1`, and
`v + 1 - α` all lie in `[M, 2M]`, `rampInteriorCoeff α (piecewiseRamp M) j k v = (1 - α * k / j) / M`. -/
theorem rampInteriorCoeff_piecewiseRamp_interior (α : ℝ) {M : ℝ} (hM : 0 < M)
    (j k : ℕ) {v : ℝ}
    (hv_lo : M < v) (hv_hi : v ≤ 2 * M)
    (hv1_lo : M < v + 1) (hv1_hi : v + 1 ≤ 2 * M)
    (hva_lo : M < v + 1 - α) (hva_hi : v + 1 - α ≤ 2 * M) :
    rampInteriorCoeff α (piecewiseRamp M) j k v = (1 - α * (k : ℝ) / (j : ℝ)) / M := by
  have h1 : piecewiseRamp M v = linearRamp M v := by
    unfold piecewiseRamp linearRamp
    rw [if_neg (not_le.mpr hv_lo), if_pos hv_hi]
  have h2 : piecewiseRamp M (v + 1) = linearRamp M (v + 1) := by
    unfold piecewiseRamp linearRamp
    rw [if_neg (not_le.mpr hv1_lo), if_pos hv1_hi]
  have h3 : piecewiseRamp M (v + 1 - α) = linearRamp M (v + 1 - α) := by
    unfold piecewiseRamp linearRamp
    rw [if_neg (not_le.mpr hva_lo), if_pos hva_hi]
  unfold rampInteriorCoeff
  rw [h1, h2, h3]
  exact rampInteriorCoeff_linearRamp α (ne_of_gt hM) j k v

/-- Below the lower strip (`v ≤ M`, `v + 1 ≤ M`, `v + 1 - α ≤ M`), `piecewiseRamp M` is constant `1`
and `rampInteriorCoeff` vanishes identically. -/
theorem rampInteriorCoeff_piecewiseRamp_below (α M : ℝ) (j k : ℕ) {v : ℝ}
    (hv : v ≤ M) (hv1 : v + 1 ≤ M) (hva : v + 1 - α ≤ M) :
    rampInteriorCoeff α (piecewiseRamp M) j k v = 0 := by
  unfold rampInteriorCoeff piecewiseRamp
  rw [if_pos hv, if_pos hv1, if_pos hva]
  ring

/-- Above the upper strip (`2M < v`, `2M < v + 1 - α`), `piecewiseRamp M` is constant
`0` and `rampInteriorCoeff` vanishes identically (`W1826` §2 line 119). -/
theorem rampInteriorCoeff_piecewiseRamp_above (α : ℝ) {M : ℝ} (hM : 0 ≤ M) (j k : ℕ) {v : ℝ}
    (hv : 2 * M < v) (hva : 2 * M < v + 1 - α) :
    rampInteriorCoeff α (piecewiseRamp M) j k v = 0 := by
  have h1 : piecewiseRamp M v = 0 := by
    unfold piecewiseRamp
    rw [if_neg (by linarith), if_neg (by linarith)]
  have h2 : piecewiseRamp M (v + 1) = 0 := by
    unfold piecewiseRamp
    rw [if_neg (by linarith), if_neg (by linarith)]
  have h3 : piecewiseRamp M (v + 1 - α) = 0 := by
    unfold piecewiseRamp
    rw [if_neg (by linarith), if_neg (by linarith)]
  unfold rampInteriorCoeff
  rw [h1, h2, h3]
  ring

/-! ## Section 3 (§4): Positive-Advance Transport Defect vs No-Return Packing Sandwich -/

/-- `D`-step positive-advance preimage `T^{-1:D} S ∩ Ω = {x ∈ Ω : ∃ j ∈ [1, D], f^[j] x ∈ S}`
(`W1826` §4 line 187). -/
def preimageWithin {α : Type*} [DecidableEq α] (D : ℕ) (f : α → α) (S Ω : Finset α) : Finset α :=
  Ω.filter (fun x => ((Finset.Icc 1 D).filter (fun j => f^[j] x ∈ S)).Nonempty)

@[simp] lemma mem_preimageWithin_iff {α : Type*} [DecidableEq α]
    {D : ℕ} {f : α → α} {S Ω : Finset α} {x : α} :
    x ∈ preimageWithin D f S Ω ↔ x ∈ Ω ∧ ∃ j ∈ Finset.Icc 1 D, f^[j] x ∈ S := by
  unfold preimageWithin Finset.Nonempty
  simp only [Finset.mem_filter]

/-- Hall / bipartite matching defect `P(S) - P(T^{-1:D} S)` on finite support `Ω`
(`W1826` §4 Eq. (190)). -/
noncomputable def defect {α : Type*} [DecidableEq α]
    (D : ℕ) (f : α → α) (p : α → ℝ) (Ω S : Finset α) : ℝ :=
  (∑ x ∈ S, p x) - (∑ x ∈ preimageWithin D f S Ω, p x)

/-- Pruned no-return witness `E_S = S \ T^{-1:D} S` (`W1826` §4 line 193). -/
def prunedNoReturn {α : Type*} [DecidableEq α] (D : ℕ) (f : α → α) (Ω S : Finset α) : Finset α :=
  S \ preimageWithin D f S Ω

/-- Family of all `D`-step no-return subsets `E ⊆ Ω`. -/
def admissibleSubsets {α : Type*} [DecidableEq α] (D : ℕ) (f : α → α) (Ω : Finset α) :
    Finset (Finset α) :=
  Ω.powerset.filter (IsNoReturnFinset D f)

/-- `∅` is always `D`-step no-return admissible in `Ω`. -/
lemma empty_mem_admissibleSubsets {α : Type*} [DecidableEq α] (D : ℕ) (f : α → α) (Ω : Finset α) :
    (∅ : Finset α) ∈ admissibleSubsets D f Ω := by
  rw [admissibleSubsets, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.empty_subset Ω, fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩

lemma admissibleSubsets_nonempty {α : Type*} [DecidableEq α] (D : ℕ) (f : α → α) (Ω : Finset α) :
    (admissibleSubsets D f Ω).Nonempty :=
  ⟨∅, empty_mem_admissibleSubsets D f Ω⟩

/-- Maximum `D`-step no-return packing weight `K_D = max_{E ⊆ Ω, IsNoReturn} ∑_{x ∈ E} p x`
(`W1826` §1 line 20). -/
noncomputable def maxPacking {α : Type*} [DecidableEq α]
    (D : ℕ) (f : α → α) (p : α → ℝ) (Ω : Finset α) : ℝ :=
  ((admissibleSubsets D f Ω).image (fun E => ∑ x ∈ E, p x)).max'
    ((admissibleSubsets_nonempty D f Ω).image _)

/-- Maximum `D`-step Hall defect `M_D = max_{S ⊆ Ω} [p(S) - p(T^{-1:D} S)]`
(`W1826` §4 Eq. (190)). -/
noncomputable def maxDefect {α : Type*} [DecidableEq α]
    (D : ℕ) (f : α → α) (p : α → ℝ) (Ω : Finset α) : ℝ :=
  (Ω.powerset.image (fun S => defect D f p Ω S)).max'
    ((Finset.powerset_nonempty Ω).image _)

/-- Every `D`-step no-return subset `E ⊆ Ω` has weight `≤ maxPacking D f p Ω`. -/
theorem le_maxPacking_of_isNoReturnFinset {α : Type*} [DecidableEq α]
    {D : ℕ} {f : α → α} {p : α → ℝ} {Ω E : Finset α}
    (hsub : E ⊆ Ω) (hE : IsNoReturnFinset D f E) :
    ∑ x ∈ E, p x ≤ maxPacking D f p Ω := by
  unfold maxPacking
  apply Finset.le_max'
  rw [Finset.mem_image]
  exact ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hE⟩, rfl⟩

/-- Every subset `S ⊆ Ω` has `defect D f p Ω S ≤ maxDefect D f p Ω`. -/
theorem defect_le_maxDefect {α : Type*} [DecidableEq α]
    (D : ℕ) (f : α → α) (p : α → ℝ) {Ω S : Finset α} (hsub : S ⊆ Ω) :
    defect D f p Ω S ≤ maxDefect D f p Ω := by
  unfold maxDefect
  apply Finset.le_max'
  rw [Finset.mem_image]
  exact ⟨S, Finset.mem_powerset.mpr hsub, rfl⟩

/-- Nonnegativity `0 ≤ maxPacking D f p Ω` (witnessed by `E = ∅`). -/
theorem maxPacking_nonneg {α : Type*} [DecidableEq α]
    (D : ℕ) (f : α → α) (p : α → ℝ) (Ω : Finset α) :
    0 ≤ maxPacking D f p Ω := by
  simpa using le_maxPacking_of_isNoReturnFinset (D := D) (f := f) (p := p)
    (Finset.empty_subset Ω) (fun _ hx => False.elim (Finset.notMem_empty _ hx))

/-- Nonnegativity `0 ≤ maxDefect D f p Ω` (witnessed by `S = ∅`). -/
theorem maxDefect_nonneg {α : Type*} [DecidableEq α]
    (D : ℕ) (f : α → α) (p : α → ℝ) (Ω : Finset α) :
    0 ≤ maxDefect D f p Ω := by
  have hpre : preimageWithin D f (∅ : Finset α) Ω = ∅ := by
    ext x
    simp
  have h0 : defect D f p Ω (∅ : Finset α) = 0 := by
    unfold defect
    simp [hpre]
  rw [← h0]
  exact defect_le_maxDefect D f p (Finset.empty_subset Ω)

/-- `prunedNoReturn D f Ω S ⊆ Ω` whenever `S ⊆ Ω`. -/
lemma prunedNoReturn_subset {α : Type*} [DecidableEq α]
    (D : ℕ) (f : α → α) {Ω S : Finset α} (hsub : S ⊆ Ω) :
    prunedNoReturn D f Ω S ⊆ Ω :=
  Finset.Subset.trans Finset.sdiff_subset hsub

/-- **Key Admissibility Lemma (`W1826` §4 line 193)**: for every `S ⊆ Ω`,
`E_S = S \ preimageWithin D f S Ω` is `D`-step no-return admissible! -/
theorem prunedNoReturn_isNoReturnFinset {α : Type*} [DecidableEq α]
    (D : ℕ) (f : α → α) {Ω S : Finset α} (hsub : S ⊆ Ω) :
    IsNoReturnFinset D f (prunedNoReturn D f Ω S) := by
  intro x hx j hj hmem
  rw [prunedNoReturn, Finset.mem_sdiff] at hx hmem
  apply hx.2
  rw [mem_preimageWithin_iff]
  exact ⟨hsub hx.1, j, hj, hmem.1⟩

/-- **Pointwise Defect-to-Pruned-Set Inequality (`W1826` §4 line 193)**: when `p ≥ 0` on `Ω`,
`defect D f p Ω S ≤ ∑_{x ∈ S \ preimageWithin D f S Ω} p x`. -/
theorem defect_le_prunedNoReturn_weight {α : Type*} [DecidableEq α]
    (D : ℕ) (f : α → α) {p : α → ℝ} {Ω : Finset α}
    (hp : ∀ x ∈ Ω, 0 ≤ p x) (S : Finset α) :
    defect D f p Ω S ≤ ∑ x ∈ prunedNoReturn D f Ω S, p x := by
  unfold defect prunedNoReturn
  let P := preimageWithin D f S Ω
  have hS : ∑ x ∈ S, p x = (∑ x ∈ S \ P, p x) + (∑ x ∈ S ∩ P, p x) := by
    conv_lhs => rw [← Finset.sdiff_union_inter S P]
    exact Finset.sum_union (Finset.disjoint_sdiff_inter S P)
  have hP : ∑ x ∈ P, p x = (∑ x ∈ P \ S, p x) + (∑ x ∈ P ∩ S, p x) := by
    conv_lhs => rw [← Finset.sdiff_union_inter P S]
    exact Finset.sum_union (Finset.disjoint_sdiff_inter P S)
  have hinter : S ∩ P = P ∩ S := Finset.inter_comm S P
  have hPS_nonneg : 0 ≤ ∑ x ∈ P \ S, p x := by
    refine Finset.sum_nonneg ?_
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hxΩ : x ∈ Ω := (mem_preimageWithin_iff.mp hx.1).1
    exact hp x hxΩ
  change (∑ x ∈ S, p x) - (∑ x ∈ P, p x) ≤ ∑ x ∈ S \ P, p x
  rw [hS, hP, hinter]
  linarith

/-- **Universal Defect-Packing Inequality (`M_D ≤ K_D`, `W1826` §4 line 193)**: for every finite
support `Ω`, every dynamical system `f : α → α`, every horizon `D : ℕ`, and every nonnegative
weight `p ≥ 0` on `Ω`, `maxDefect D f p Ω ≤ maxPacking D f p Ω`. -/
theorem maxDefect_le_maxPacking {α : Type*} [DecidableEq α]
    (D : ℕ) (f : α → α) {p : α → ℝ} {Ω : Finset α} (hp : ∀ x ∈ Ω, 0 ≤ p x) :
    maxDefect D f p Ω ≤ maxPacking D f p Ω := by
  unfold maxDefect
  apply Finset.max'_le
  intro v hv
  rw [Finset.mem_image] at hv
  rcases hv with ⟨S, hS, rfl⟩
  rw [Finset.mem_powerset] at hS
  exact le_trans (defect_le_prunedNoReturn_weight D f hp S)
    (le_maxPacking_of_isNoReturnFinset (prunedNoReturn_subset D f hS)
      (prunedNoReturn_isNoReturnFinset D f hS))

/-- Horizon monotonicity of `preimageWithin`: `D₁ ≤ D₂ → T^{-1:D₁} S ⊆ T^{-1:D₂} S`. -/
theorem preimageWithin_mono_horizon {α : Type*} [DecidableEq α]
    {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (f : α → α) (S Ω : Finset α) :
    preimageWithin D₁ f S Ω ⊆ preimageWithin D₂ f S Ω := by
  intro x hx
  rw [mem_preimageWithin_iff] at hx ⊢
  rcases hx with ⟨hxΩ, j, hj, hmem⟩
  rw [Finset.mem_Icc] at hj
  exact ⟨hxΩ, j, Finset.mem_Icc.mpr ⟨hj.1, le_trans hj.2 hD⟩, hmem⟩

/-- Horizon antitonicity of `defect`: for `p ≥ 0` on `Ω` and `D₁ ≤ D₂`,
`defect D₂ f p Ω S ≤ defect D₁ f p Ω S`. -/
theorem defect_anti_horizon {α : Type*} [DecidableEq α]
    {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (f : α → α) {p : α → ℝ} {Ω : Finset α}
    (hp : ∀ x ∈ Ω, 0 ≤ p x) (S : Finset α) :
    defect D₂ f p Ω S ≤ defect D₁ f p Ω S := by
  unfold defect
  have hsub := preimageWithin_mono_horizon hD f S Ω
  have hle : ∑ x ∈ preimageWithin D₁ f S Ω, p x ≤ ∑ x ∈ preimageWithin D₂ f S Ω, p x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x hx _ => hp x (mem_preimageWithin_iff.mp hx).1)
  linarith

/-- Horizon antitonicity of `maxDefect` (`M_{D₂} ≤ M_{D₁}` for `D₁ ≤ D₂`). -/
theorem maxDefect_anti_horizon {α : Type*} [DecidableEq α]
    {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (f : α → α) {p : α → ℝ} {Ω : Finset α}
    (hp : ∀ x ∈ Ω, 0 ≤ p x) :
    maxDefect D₂ f p Ω ≤ maxDefect D₁ f p Ω := by
  unfold maxDefect
  apply Finset.max'_le
  intro v hv
  rw [Finset.mem_image] at hv
  rcases hv with ⟨S, hS, rfl⟩
  rw [Finset.mem_powerset] at hS
  exact le_trans (defect_anti_horizon hD f hp S) (defect_le_maxDefect D₁ f p hS)

/-- Horizon antitonicity of `maxPacking` (`K_{D₂} ≤ K_{D₁}` for `D₁ ≤ D₂`). -/
theorem maxPacking_anti_horizon {α : Type*} [DecidableEq α]
    {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (f : α → α) (p : α → ℝ) (Ω : Finset α) :
    maxPacking D₂ f p Ω ≤ maxPacking D₁ f p Ω := by
  unfold maxPacking
  apply Finset.max'_le
  intro v hv
  rw [Finset.mem_image] at hv
  rcases hv with ⟨E, hE, rfl⟩
  rw [admissibleSubsets, Finset.mem_filter, Finset.mem_powerset] at hE
  exact le_maxPacking_of_isNoReturnFinset hE.1 (isNoReturnFinset_anti_horizon hD hE.2)

/-- A valid `D`-step positive-advance partial matching / transport flow `π : α × α → ℝ` on `Ω`
(`W1826` §1 lines 58–60 & §4 lines 187–191). -/
structure IsValidAdvanceFlow {α : Type*} (D : ℕ) (f : α → α) (p : α → ℝ)
    (Ω : Finset α) (π : α × α → ℝ) : Prop where
  nonneg : ∀ x ∈ Ω, ∀ y ∈ Ω, 0 ≤ π (x, y)
  supported : ∀ x ∈ Ω, ∀ y ∈ Ω, 0 < π (x, y) → ∃ j ∈ Finset.Icc 1 D, f^[j] x = y
  row_le : ∀ x ∈ Ω, ∑ y ∈ Ω, π (x, y) ≤ p x
  col_le : ∀ y ∈ Ω, ∑ x ∈ Ω, π (x, y) ≤ p y

/-- An arbitrary-horizon (`1 ≤ j < ∞`) positive-advance partial matching / transport flow `π` on
`Ω` (`M_∞` regime of `W1826` §1 line 59 & §4 line 193). -/
structure IsValidUnlimitedAdvanceFlow {α : Type*} (f : α → α) (p : α → ℝ)
    (Ω : Finset α) (π : α × α → ℝ) : Prop where
  nonneg : ∀ x ∈ Ω, ∀ y ∈ Ω, 0 ≤ π (x, y)
  supported : ∀ x ∈ Ω, ∀ y ∈ Ω, 0 < π (x, y) → ∃ j : ℕ, 1 ≤ j ∧ f^[j] x = y
  row_le : ∀ x ∈ Ω, ∑ y ∈ Ω, π (x, y) ≤ p x
  col_le : ∀ y ∈ Ω, ∑ x ∈ Ω, π (x, y) ≤ p y

/-- Unmatched mass of a transport flow `π` on `Ω`:
`∑_{y ∈ Ω} p y - ∑_{x ∈ Ω} ∑_{y ∈ Ω} π (x, y)`. -/
noncomputable def unmatchedMass {α : Type*} (p : α → ℝ) (Ω : Finset α) (π : α × α → ℝ) : ℝ :=
  (∑ y ∈ Ω, p y) - ∑ x ∈ Ω, ∑ y ∈ Ω, π (x, y)

/-- Increasing the delay budget `D₁ ≤ D₂` preserves `IsValidAdvanceFlow`. -/
theorem isValidAdvanceFlow_mono_horizon {α : Type*} {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    {f : α → α} {p : α → ℝ} {Ω : Finset α} {π : α × α → ℝ}
    (hπ : IsValidAdvanceFlow D₁ f p Ω π) : IsValidAdvanceFlow D₂ f p Ω π where
  nonneg := hπ.nonneg
  supported := by
    intro x hx y hy hpos
    rcases hπ.supported x hx y hy hpos with ⟨j, hj, heq⟩
    rw [Finset.mem_Icc] at hj
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj.1, le_trans hj.2 hD⟩, heq⟩
  row_le := hπ.row_le
  col_le := hπ.col_le

/-- Every `D`-step valid advance flow is also a valid arbitrary-horizon advance flow
(`M_∞ ≤ M_D`). -/
theorem isValidAdvanceFlow_implies_unlimited {α : Type*} {D : ℕ}
    {f : α → α} {p : α → ℝ} {Ω : Finset α} {π : α × α → ℝ}
    (hπ : IsValidAdvanceFlow D f p Ω π) : IsValidUnlimitedAdvanceFlow f p Ω π where
  nonneg := hπ.nonneg
  supported := by
    intro x hx y hy hpos
    rcases hπ.supported x hx y hy hpos with ⟨j, hj, heq⟩
    exact ⟨j, (Finset.mem_Icc.mp hj).1, heq⟩
  row_le := hπ.row_le
  col_le := hπ.col_le

/-- **Transport / Bipartite Flow Weak Duality (`W1826` §4 Eq. (190))**: for every valid `D`-step
flow `π` on `Ω` and every subset `S ⊆ Ω`, `defect D f p Ω S ≤ unmatchedMass p Ω π`. -/
theorem defect_le_unmatchedMass {α : Type*} [DecidableEq α]
    {D : ℕ} {f : α → α} {p : α → ℝ} {Ω S : Finset α} {π : α × α → ℝ}
    (hπ : IsValidAdvanceFlow D f p Ω π) (hS : S ⊆ Ω) :
    defect D f p Ω S ≤ unmatchedMass p Ω π := by
  let P := preimageWithin D f S Ω
  have hP_sub : P ⊆ Ω := fun _ hx => (mem_preimageWithin_iff.mp hx).1
  have hsplit_sum : ∀ {T : Finset α}, T ⊆ Ω → ∀ g : α → ℝ,
      ∑ z ∈ Ω, g z = (∑ z ∈ Ω \ T, g z) + (∑ z ∈ T, g z) := by
    intro T hT g
    have hd : Disjoint (Ω \ T) T :=
      Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2)
    rw [← Finset.sum_union hd, Finset.sdiff_union_of_subset hT]
  -- Every positive flow into `y ∈ S` originates from `x ∈ P`
  have hzero_outside : ∀ y ∈ S, ∀ x ∈ Ω \ P, π (x, y) = 0 := by
    intro y hy x hx
    rw [Finset.mem_sdiff] at hx
    have hnn := hπ.nonneg x hx.1 y (hS hy)
    by_contra hne
    have hpos : 0 < π (x, y) := lt_of_le_of_ne hnn (Ne.symm hne)
    rcases hπ.supported x hx.1 y (hS hy) hpos with ⟨j, hj, heq⟩
    apply hx.2
    rw [mem_preimageWithin_iff]
    exact ⟨hx.1, j, hj, heq.symm ▸ hy⟩
  have hin_S :
      ∑ y ∈ S, ∑ x ∈ Ω, π (x, y) ≤ ∑ x ∈ P, p x := by
    have hrestrict :
        ∑ y ∈ S, ∑ x ∈ Ω, π (x, y) = ∑ y ∈ S, ∑ x ∈ P, π (x, y) := by
      refine Finset.sum_congr rfl ?_
      intro y hy
      rw [hsplit_sum hP_sub (fun x => π (x, y))]
      have hz : ∑ x ∈ Ω \ P, π (x, y) = 0 :=
        Finset.sum_eq_zero (fun x hx => hzero_outside y hy x hx)
      rw [hz, zero_add]
    rw [hrestrict, Finset.sum_comm]
    calc
      ∑ x ∈ P, ∑ y ∈ S, π (x, y)
          ≤ ∑ x ∈ P, ∑ y ∈ Ω, π (x, y) := by
            refine Finset.sum_le_sum ?_
            intro x hx
            exact Finset.sum_le_sum_of_subset_of_nonneg hS
              (fun y hy _ => hπ.nonneg x (hP_sub hx) y hy)
      _ ≤ ∑ x ∈ P, p x := Finset.sum_le_sum (fun x hx => hπ.row_le x (hP_sub hx))
  have hin_compl :
      ∑ y ∈ Ω \ S, ∑ x ∈ Ω, π (x, y) ≤ ∑ y ∈ Ω \ S, p y :=
    Finset.sum_le_sum (fun y hy => hπ.col_le y (Finset.mem_sdiff.mp hy).1)
  have htot_flow :
      ∑ x ∈ Ω, ∑ y ∈ Ω, π (x, y) ≤ (∑ y ∈ Ω \ S, p y) + (∑ x ∈ P, p x) := by
    rw [Finset.sum_comm, hsplit_sum hS (fun y => ∑ x ∈ Ω, π (x, y))]
    linarith [hin_compl, hin_S]
  have htot_p : ∑ y ∈ Ω, p y = (∑ y ∈ Ω \ S, p y) + (∑ y ∈ S, p y) :=
    hsplit_sum hS p
  unfold defect unmatchedMass
  change (∑ x ∈ S, p x) - (∑ x ∈ P, p x) ≤ (∑ y ∈ Ω, p y) - ∑ x ∈ Ω, ∑ y ∈ Ω, π (x, y)
  linarith

/-- Maximizing `defect_le_unmatchedMass` over all `S ⊆ Ω` yields
`maxDefect D f p Ω ≤ unmatchedMass p Ω π` for every valid `D`-step flow `π`. -/
theorem maxDefect_le_unmatchedMass {α : Type*} [DecidableEq α]
    {D : ℕ} {f : α → α} {p : α → ℝ} {Ω : Finset α} {π : α × α → ℝ}
    (hπ : IsValidAdvanceFlow D f p Ω π) :
    maxDefect D f p Ω ≤ unmatchedMass p Ω π := by
  unfold maxDefect
  apply Finset.max'_le
  intro v hv
  rw [Finset.mem_image] at hv
  rcases hv with ⟨S, hS, rfl⟩
  exact defect_le_unmatchedMass hπ (Finset.mem_powerset.mp hS)

/-- **Primal-Dual Witness Equality Certificate**: if `π` is a valid `D`-step flow and `S ⊆ Ω`
satisfies `unmatchedMass p Ω π ≤ defect D f p Ω S`, then
`maxDefect D f p Ω = unmatchedMass p Ω π = defect D f p Ω S`. -/
theorem strong_duality_of_flow_and_cut {α : Type*} [DecidableEq α]
    {D : ℕ} {f : α → α} {p : α → ℝ} {Ω S : Finset α} {π : α × α → ℝ}
    (hπ : IsValidAdvanceFlow D f p Ω π) (hS : S ⊆ Ω)
    (hmatch : unmatchedMass p Ω π ≤ defect D f p Ω S) :
    maxDefect D f p Ω = unmatchedMass p Ω π ∧ defect D f p Ω S = unmatchedMass p Ω π := by
  have h1 := defect_le_maxDefect D f p hS
  have h2 := maxDefect_le_unmatchedMass hπ
  exact ⟨by linarith, by linarith⟩

/-- A set `E : Set α` is infinite-horizon future-avoiding (`W1826` §4 lines 193–194) if no element
of `E` ever lands in `E` at any strictly positive step `j ≥ 1`. -/
def IsFutureAvoiding {α : Type*} (f : α → α) (E : Set α) : Prop :=
  ∀ x ∈ E, ∀ j : ℕ, 1 ≤ j → f^[j] x ∉ E

/-- Every infinite-horizon future-avoiding finite set is `D`-step no-return admissible for all `D`. -/
theorem isFutureAvoiding_implies_isNoReturnFinset {α : Type*} {f : α → α} {E : Finset α}
    (hE : IsFutureAvoiding f (E : Set α)) (D : ℕ) :
    IsNoReturnFinset D f E := by
  intro x hx j hj
  exact hE x hx j (Finset.mem_Icc.mp hj).1

/-- **Infinite-Horizon Future-Avoiding Converse (`W1826` §4 lines 193–194)**: if `E ⊆ Ω` avoids
its entire positive future (`∀ x ∈ E, ∀ j ≥ 1, f^[j] x ∉ E`), then under **every** arbitrary-horizon
(`1 ≤ j < ∞`) positive-advance flow `π` on `Ω`, the unmatched mass is at least `∑_{x ∈ E} p x`!

Proof (5-line strict-forward-image invariance argument of `W1826` line 194): let
`F_+ = {y ∈ Ω : ∃ x ∈ E, ∃ j ≥ 1, f^[j] x = y}` and `U = E ∪ F_+ ⊆ Ω`. Then `E ∩ F_+ = ∅`,
and every positive advance `j ≥ 1` maps `U` into `F_+`, so all flow leaving `U` must enter `F_+`,
whose target capacity is at most `p(F_+)`, leaving at least `p(U) - p(F_+) = p(E)` mass unmatched. -/
theorem futureAvoiding_weight_le_unlimited_unmatchedMass {α : Type*}
    {f : α → α} {p : α → ℝ} {Ω E : Finset α} {π : α × α → ℝ}
    (hsub : E ⊆ Ω) (hE : IsFutureAvoiding f (E : Set α))
    (hπ : IsValidUnlimitedAdvanceFlow f p Ω π) :
    ∑ x ∈ E, p x ≤ unmatchedMass p Ω π := by
  classical
  let F_Ω : Finset α := Ω.filter (fun y => ∃ x ∈ E, ∃ j : ℕ, 1 ≤ j ∧ f^[j] x = y)
  let U : Finset α := E ∪ F_Ω
  have hF_sub : F_Ω ⊆ Ω := Finset.filter_subset _ Ω
  have hU_sub : U ⊆ Ω := Finset.union_subset hsub hF_sub
  have hdisj : Disjoint E F_Ω := by
    rw [Finset.disjoint_left]
    intro y hyE hyF
    rw [Finset.mem_filter] at hyF
    rcases hyF.2 with ⟨x, hxE, j, hj, rfl⟩
    exact hE x hxE j hj hyE
  -- Every positive advance from `u ∈ U` that lands in `Ω` lands in `F_Ω`
  have hzero_out : ∀ u ∈ U, ∀ y ∈ Ω \ F_Ω, π (u, y) = 0 := by
    intro u hu y hy
    rw [Finset.mem_sdiff] at hy
    have hnn := hπ.nonneg u (hU_sub hu) y hy.1
    by_contra hne
    have hpos : 0 < π (u, y) := lt_of_le_of_ne hnn (Ne.symm hne)
    rcases hπ.supported u (hU_sub hu) y hy.1 hpos with ⟨j, hj, heq⟩
    apply hy.2
    rw [Finset.mem_filter]
    refine ⟨hy.1, ?_⟩
    rw [Finset.mem_union] at hu
    rcases hu with huE | huF
    · exact ⟨u, huE, j, hj, heq⟩
    · rw [Finset.mem_filter] at huF
      rcases huF.2 with ⟨x, hxE, m, hm, rfl⟩
      refine ⟨x, hxE, j + m, by omega, ?_⟩
      rw [Function.iterate_add_apply]
      exact heq
  have hout_U :
      ∑ u ∈ U, ∑ y ∈ Ω, π (u, y) ≤ ∑ y ∈ F_Ω, p y := by
    have hsplit_F : ∀ g : α → ℝ,
        ∑ z ∈ Ω, g z = (∑ z ∈ Ω \ F_Ω, g z) + (∑ z ∈ F_Ω, g z) := by
      intro g
      have hd : Disjoint (Ω \ F_Ω) F_Ω :=
        Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2)
      rw [← Finset.sum_union hd, Finset.sdiff_union_of_subset hF_sub]
    have hrestrict :
        ∑ u ∈ U, ∑ y ∈ Ω, π (u, y) = ∑ u ∈ U, ∑ y ∈ F_Ω, π (u, y) := by
      refine Finset.sum_congr rfl ?_
      intro u hu
      rw [hsplit_F (fun y => π (u, y))]
      have hz : ∑ y ∈ Ω \ F_Ω, π (u, y) = 0 :=
        Finset.sum_eq_zero (fun y hy => hzero_out u hu y hy)
      rw [hz, zero_add]
    rw [hrestrict, Finset.sum_comm]
    calc
      ∑ y ∈ F_Ω, ∑ u ∈ U, π (u, y)
          ≤ ∑ y ∈ F_Ω, ∑ x ∈ Ω, π (x, y) := by
            refine Finset.sum_le_sum ?_
            intro y hy
            exact Finset.sum_le_sum_of_subset_of_nonneg hU_sub
              (fun x hx _ => hπ.nonneg x hx y (hF_sub hy))
      _ ≤ ∑ y ∈ F_Ω, p y := Finset.sum_le_sum (fun y hy => hπ.col_le y (hF_sub hy))
  have hout_compl :
      ∑ x ∈ Ω \ U, ∑ y ∈ Ω, π (x, y) ≤ ∑ x ∈ Ω \ U, p x :=
    Finset.sum_le_sum (fun x hx => hπ.row_le x (Finset.mem_sdiff.mp hx).1)
  have hsplit_U : ∀ g : α → ℝ,
      ∑ z ∈ Ω, g z = (∑ z ∈ Ω \ U, g z) + (∑ z ∈ U, g z) := by
    intro g
    have hd : Disjoint (Ω \ U) U :=
      Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2)
    rw [← Finset.sum_union hd, Finset.sdiff_union_of_subset hU_sub]
  have htot_flow :
      ∑ x ∈ Ω, ∑ y ∈ Ω, π (x, y) ≤ (∑ x ∈ Ω \ U, p x) + (∑ y ∈ F_Ω, p y) := by
    rw [hsplit_U (fun x => ∑ y ∈ Ω, π (x, y))]
    linarith [hout_compl, hout_U]
  have htot_p :
      ∑ x ∈ Ω, p x = (∑ x ∈ Ω \ U, p x) + (∑ x ∈ E, p x) + (∑ y ∈ F_Ω, p y) := by
    rw [hsplit_U p, Finset.sum_union hdisj, add_assoc]
  unfold unmatchedMass
  linarith

/-- Specialization of `futureAvoiding_weight_le_unlimited_unmatchedMass` to any `D`-step valid
advance flow `π`, completing the two-sided sandwich
`∑_{x ∈ E} p x ≤ unmatchedMass p Ω π` (alongside `maxDefect D f p Ω ≤ maxPacking D f p Ω`) of
`W1826` §4 lines 193–194. -/
theorem futureAvoiding_weight_le_unmatchedMass {α : Type*} {D : ℕ}
    {f : α → α} {p : α → ℝ} {Ω E : Finset α} {π : α × α → ℝ}
    (hsub : E ⊆ Ω) (hE : IsFutureAvoiding f (E : Set α))
    (hπ : IsValidAdvanceFlow D f p Ω π) :
    ∑ x ∈ E, p x ≤ unmatchedMass p Ω π :=
  futureAvoiding_weight_le_unlimited_unmatchedMass hsub hE
    (isValidAdvanceFlow_implies_unlimited hπ)

/-! ## Section 4 (§§3–4): Even-Unimodal `d`-Spaced Domination & Explicit Interval Constants -/

/-- For an even function `g : ℝ → ℝ` that is antitone on `[0, ∞)`, `|a| ≤ |b| → g b ≤ g a`. -/
lemma even_antitoneOn_of_abs_le {g : ℝ → ℝ}
    (hg_even : ∀ x : ℝ, g (-x) = g x) (hg_anti : AntitoneOn g (Set.Ici 0))
    {a b : ℝ} (hab : |a| ≤ |b|) : g b ≤ g a := by
  have hga : g |a| = g a := by
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_neg ha, hg_even]
  have hgb : g |b| = g b := by
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg hb]
    · rw [abs_of_neg hb, hg_even]
  rw [← hga, ← hgb]
  exact hg_anti (abs_nonneg a) (abs_nonneg b) hab

/-- Adjacent `d`-separation implies multi-step separation `x i + (j - i) * d ≤ x j` for `i ≤ j`. -/
lemma spaced_gap_of_adj_le {n : ℕ} {x : Fin n → ℝ} {d : ℝ}
    (hspaced : ∀ k : ℕ, (hk : k + 1 < n) → x ⟨k, Nat.lt_of_succ_lt hk⟩ + d ≤ x ⟨k + 1, hk⟩)
    {i j : Fin n} (hij : i.1 ≤ j.1) :
    x i + ((j.1 - i.1 : ℕ) : ℝ) * d ≤ x j := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j.1 = i.1 + m := ⟨j.1 - i.1, (Nat.add_sub_of_le hij).symm⟩
  have hsub : j.1 - i.1 = m := by omega
  rw [hsub]
  have hgen : ∀ m : ℕ, (hlt : i.1 + m < n) →
      x i + (m : ℝ) * d ≤ x ⟨i.1 + m, hlt⟩ := by
    intro m
    induction m with
    | zero =>
      intro hlt
      simp
    | succ m ih =>
      intro hlt
      have hlt' : i.1 + m < n := Nat.lt_of_succ_lt hlt
      have hstep := hspaced (i.1 + m) hlt
      have hih := ih hlt'
      have hidx : (⟨i.1 + (m + 1), hlt⟩ : Fin n) = ⟨i.1 + m + 1, by omega⟩ := by
        apply Fin.ext
        dsimp only
        omega
      rw [hidx]
      push_cast
      linarith
  have hfin : (⟨i.1 + m, hm ▸ j.2⟩ : Fin n) = j := by
    ext; exact hm.symm
  simpa [hfin] using hgen m (hm ▸ j.2)

/-- Every nonempty `Fin n` sequence `x` attains its minimum absolute value at some index `i₀`. -/
lemma exists_min_abs_fin {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ i₀ : Fin n, ∀ i : Fin n, |x i₀| ≤ |x i| := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n => |x i|) hne
  exact ⟨i₀, fun i => hi₀ i (Finset.mem_univ i)⟩

/-- **Exact Lattice-Translate Contraction Lemma**: if `x : Fin n → ℝ` is `d`-separated (`0 < d`)
and `i₀` minimizes `|x i|`, then for every `i : Fin n`,
`|x i₀ + ((i.1 : ℤ) - (i₀.1 : ℤ)) * d| ≤ |x i|`. -/
lemma abs_translate_lattice_le_of_min_abs {n : ℕ} {x : Fin n → ℝ} {d : ℝ} (hd : 0 < d)
    (hspaced : ∀ k : ℕ, (hk : k + 1 < n) → x ⟨k, Nat.lt_of_succ_lt hk⟩ + d ≤ x ⟨k + 1, hk⟩)
    {i₀ : Fin n} (hmin : ∀ i : Fin n, |x i₀| ≤ |x i|) (i : Fin n) :
    |x i₀ + (((i.1 : ℤ) - (i₀.1 : ℤ) : ℤ) : ℝ) * d| ≤ |x i| := by
  rcases lt_trichotomy i.1 i₀.1 with hlt | heq | hgt
  · -- `i < i₀`: `x i ≤ x i₀ - k * d` with `k = i₀ - i ≥ 1`
    let k : ℕ := i₀.1 - i.1
    have hk_pos : (0 : ℝ) < (k : ℝ) * d := by
      have hk1 : 1 ≤ k := by omega
      positivity
    have hgap := spaced_gap_of_adj_le hspaced (le_of_lt hlt)
    have hcast : (((i.1 : ℤ) - (i₀.1 : ℤ) : ℤ) : ℝ) = -(k : ℝ) := by
      have hcast_z : (i.1 : ℤ) - (i₀.1 : ℤ) = -(k : ℤ) := by
        dsimp only [k]; omega
      exact_mod_cast hcast_z
    rw [hcast]
    have hxi_le : x i ≤ x i₀ - (k : ℝ) * d := by
      dsimp only [k]; linarith
    have hmin_i := hmin i
    -- Cannot have `0 < x i < x i₀`, hence `x i ≤ 0` whenever `x i₀ > 0`
    rcases le_or_gt (x i₀) 0 with hxi0 | hxi0
    · have hxi_neg : x i < 0 := by linarith
      have hlat_neg : x i₀ + -(k : ℝ) * d < 0 := by linarith
      rw [abs_of_neg hlat_neg, abs_of_neg hxi_neg]
      linarith
    · have hxi_nonpos : x i ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hlt_x : x i < x i₀ := by linarith
        rw [abs_of_pos hxi0, abs_of_pos hpos] at hmin_i
        linarith
      rw [abs_of_pos hxi0, abs_of_nonpos hxi_nonpos] at hmin_i
      rw [abs_of_nonpos hxi_nonpos, abs_le]
      constructor <;> linarith
  · -- `i = i₀`
    have hfin : i = i₀ := Fin.ext heq
    subst hfin
    simp
  · -- `i > i₀`: `x i ≥ x i₀ + k * d` with `k = i - i₀ ≥ 1`
    let k : ℕ := i.1 - i₀.1
    have hk_pos : (0 : ℝ) < (k : ℝ) * d := by
      have hk1 : 1 ≤ k := by omega
      positivity
    have hgap := spaced_gap_of_adj_le hspaced (le_of_lt hgt)
    have hcast : (((i.1 : ℤ) - (i₀.1 : ℤ) : ℤ) : ℝ) = (k : ℝ) := by
      have hcast_z : (i.1 : ℤ) - (i₀.1 : ℤ) = (k : ℤ) := by
        dsimp only [k]; omega
      exact_mod_cast hcast_z
    rw [hcast]
    have hxi_ge : x i₀ + (k : ℝ) * d ≤ x i := by
      dsimp only [k]; linarith
    have hmin_i := hmin i
    rcases le_or_gt 0 (x i₀) with hxi0 | hxi0
    · have hlat_pos : 0 < x i₀ + (k : ℝ) * d := by linarith
      have hxi_pos : 0 < x i := by linarith
      rw [abs_of_pos hlat_pos, abs_of_pos hxi_pos]
      exact hxi_ge
    · have hxi_nonneg : 0 ≤ x i := by
        by_contra hneg
        push Not at hneg
        have hgt_x : x i₀ < x i := by linarith
        rw [abs_of_neg hxi0, abs_of_neg hneg] at hmin_i
        linarith
      rw [abs_of_neg hxi0, abs_of_nonneg hxi_nonneg] at hmin_i
      rw [abs_of_nonneg hxi_nonneg, abs_le]
      constructor <;> linarith

/-- **Term-by-Term `d ℤ`-Translate Domination (`W1826` §3 line 146)**: for every even, nonnegative
function `g : ℝ → ℝ` that is antitone on `[0, ∞)` and every nonempty `d`-separated sequence
`x : Fin n → ℝ` (`0 < d`), there exists `i₀ : Fin n` such that `x` is dominated term-by-term by
the lattice translate `x i₀ + k * d` (`-(n - 1) ≤ k ≤ n - 1`). -/
theorem even_unimodal_spaced_translate_domination {n : ℕ} (hn : 0 < n)
    {g : ℝ → ℝ} (hg_nonneg : ∀ u : ℝ, 0 ≤ g u) (hg_even : ∀ u : ℝ, g (-u) = g u)
    (hg_anti : AntitoneOn g (Set.Ici 0))
    {d : ℝ} (hd : 0 < d) {x : Fin n → ℝ}
    (hspaced : ∀ k : ℕ, (hk : k + 1 < n) → x ⟨k, Nat.lt_of_succ_lt hk⟩ + d ≤ x ⟨k + 1, hk⟩) :
    ∃ i₀ : Fin n,
      (∀ i : Fin n, g (x i) ≤ g (x i₀ + (((i.1 : ℤ) - (i₀.1 : ℤ) : ℤ) : ℝ) * d)) ∧
        ∑ i : Fin n, g (x i) ≤
          ∑ k ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ), g (x i₀ + (k : ℝ) * d) := by
  obtain ⟨i₀, hmin⟩ := exists_min_abs_fin hn x
  have hpt : ∀ i : Fin n,
      g (x i) ≤ g (x i₀ + (((i.1 : ℤ) - (i₀.1 : ℤ) : ℤ) : ℝ) * d) := fun i =>
    even_antitoneOn_of_abs_le hg_even hg_anti
      (abs_translate_lattice_le_of_min_abs hd hspaced hmin i)
  refine ⟨i₀, hpt, ?_⟩
  let φ : Fin n → ℤ := fun i => (i.1 : ℤ) - (i₀.1 : ℤ)
  have hφ_inj : Set.InjOn φ ↑(Finset.univ : Finset (Fin n)) := by
    intro i _ j _ heq
    dsimp only [φ] at heq
    exact Fin.ext (by omega)
  have hφ_mem : ∀ i : Fin n,
      φ i ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ) := by
    intro i
    rw [Finset.mem_Icc]
    have hi := i.2
    have hi0 := i₀.2
    dsimp only [φ]
    omega
  calc
    ∑ i : Fin n, g (x i)
        ≤ ∑ i : Fin n, g (x i₀ + (φ i : ℝ) * d) :=
          Finset.sum_le_sum (fun i _ => hpt i)
    _ = ∑ k ∈ Finset.univ.image φ, g (x i₀ + (k : ℝ) * d) := by
          rw [Finset.sum_image hφ_inj]
    _ ≤ ∑ k ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ), g (x i₀ + (k : ℝ) * d) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hg_nonneg _)
          intro k hk
          rw [Finset.mem_image] at hk
          rcases hk with ⟨i, _, rfl⟩
          exact hφ_mem i

/-- One-sided nonnegative `d`-spaced bound: if `0 ≤ x i` for all `i : Fin n` and `x` is
`d`-separated (`0 ≤ d`), then `∑ i, g (x i) ≤ g 0 + ∑ k ∈ Finset.Icc 1 n, g (k * d)`. -/
theorem even_unimodal_nonneg_spaced_le {n : ℕ}
    {g : ℝ → ℝ} (hg_nonneg : ∀ u : ℝ, 0 ≤ g u) (hg_anti : AntitoneOn g (Set.Ici 0))
    {d : ℝ} (hd : 0 ≤ d) {x : Fin n → ℝ} (hx_nonneg : ∀ i : Fin n, 0 ≤ x i)
    (hspaced : ∀ k : ℕ, (hk : k + 1 < n) → x ⟨k, Nat.lt_of_succ_lt hk⟩ + d ≤ x ⟨k + 1, hk⟩) :
    ∑ i : Fin n, g (x i) ≤ g 0 + ∑ k ∈ Finset.Icc 1 n, g ((k : ℝ) * d) := by
  cases n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hIcc : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by decide
    rw [hIcc, Finset.sum_empty, add_zero]
    exact hg_nonneg 0
  | succ m =>
    let i0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    have hpt : ∀ i : Fin (m + 1), g (x i) ≤ g ((i.1 : ℝ) * d) := by
      intro i
      have hgap := spaced_gap_of_adj_le hspaced (i := i0) (j := i) (Nat.zero_le i.1)
      simp only [i0, Nat.sub_zero] at hgap
      have h0 : 0 ≤ (i.1 : ℝ) * d := by positivity
      have hx_ge : (i.1 : ℝ) * d ≤ x i := by linarith [hx_nonneg i0]
      exact hg_anti h0 (hx_nonneg i) hx_ge
    calc
      ∑ i : Fin (m + 1), g (x i)
          ≤ ∑ i : Fin (m + 1), g ((i.1 : ℝ) * d) := Finset.sum_le_sum (fun i _ => hpt i)
      _ = ∑ k ∈ Finset.range (m + 1), g ((k : ℝ) * d) :=
            Fin.sum_univ_eq_sum_range (fun k : ℕ => g ((k : ℝ) * d)) (m + 1)
      _ = g 0 + ∑ k ∈ Finset.Icc 1 m, g ((k : ℝ) * d) := by
            rw [Finset.sum_range_succ' _ m]
            simp only [Nat.cast_zero, zero_mul, add_comm (∑ _ ∈ _, _)]
            congr 1
            refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_range] at hk
              rw [Finset.mem_Icc]; omega
            · intro a _ b _ h; omega
            · intro b hb
              rw [Finset.mem_Icc] at hb
              exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro k _; push_cast; rfl
      _ ≤ g 0 + ∑ k ∈ Finset.Icc 1 (m + 1), g ((k : ℝ) * d) := by
            have hsub_Icc : Finset.Icc 1 m ⊆ Finset.Icc 1 (m + 1) := by
              intro k hk
              rw [Finset.mem_Icc] at hk ⊢
              omega
            have hsum_le :
                ∑ k ∈ Finset.Icc 1 m, g ((k : ℝ) * d) ≤
                  ∑ k ∈ Finset.Icc 1 (m + 1), g ((k : ℝ) * d) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun k _ _ => hg_nonneg _)
            linarith

/-- **Universal Origin-Centered Even-Unimodal `d`-Spaced Bound**: for EVERY `n : ℕ`, EVERY even,
nonnegative `g : ℝ → ℝ` antitone on `[0, ∞)`, and EVERY `d`-separated sequence `x : Fin n → ℝ`
(`0 ≤ d`), `∑ i, g (x i) ≤ 2 * g 0 + 2 * ∑_{k=1}^n g (k * d)`. -/
theorem even_unimodal_spaced_le_two_mul {n : ℕ}
    {g : ℝ → ℝ} (hg_nonneg : ∀ u : ℝ, 0 ≤ g u) (hg_even : ∀ u : ℝ, g (-u) = g u)
    (hg_anti : AntitoneOn g (Set.Ici 0))
    {d : ℝ} (hd : 0 ≤ d) {x : Fin n → ℝ}
    (hspaced : ∀ k : ℕ, (hk : k + 1 < n) → x ⟨k, Nat.lt_of_succ_lt hk⟩ + d ≤ x ⟨k + 1, hk⟩) :
    ∑ i : Fin n, g (x i) ≤ 2 * g 0 + 2 * ∑ k ∈ Finset.Icc 1 n, g ((k : ℝ) * d) := by
  -- Split `Finset.univ` into nonnegative points (`0 ≤ x i`) and negative points (`x i < 0`)
  let S_pos : Finset (Fin n) := Finset.univ.filter (fun i => 0 ≤ x i)
  let S_neg : Finset (Fin n) := Finset.univ.filter (fun i => x i < 0)
  have hsplit : ∑ i : Fin n, g (x i) = (∑ i ∈ S_pos, g (x i)) + (∑ i ∈ S_neg, g (x i)) := by
    have hunion : (Finset.univ : Finset (Fin n)) = S_pos ∪ S_neg := by
      ext i
      simp only [S_pos, S_neg, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      exact le_or_gt 0 (x i)
    have hdisj : Disjoint S_pos S_neg := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [S_pos, S_neg, Finset.mem_filter] at h1 h2
      linarith
    conv_lhs => rw [hunion]
    exact Finset.sum_union hdisj
  -- Bound `S_pos`
  have hpos_bound : ∑ i ∈ S_pos, g (x i) ≤ g 0 + ∑ k ∈ Finset.Icc 1 n, g ((k : ℝ) * d) := by
    by_cases hne : S_pos.Nonempty
    · let i_min := S_pos.min' hne
      have hi_min_nonneg : 0 ≤ x i_min := (Finset.mem_filter.mp (Finset.min'_mem S_pos hne)).2
      let φ : Fin n → ℕ := fun i => i.1 - i_min.1
      have hφ_inj : Set.InjOn φ ↑S_pos := by
        intro i hi j hj heq
        have hi_le : i_min ≤ i := Finset.min'_le S_pos i hi
        have hj_le : i_min ≤ j := Finset.min'_le S_pos j hj
        have hi_val : i_min.1 ≤ i.1 := hi_le
        have hj_val : i_min.1 ≤ j.1 := hj_le
        dsimp only [φ] at heq
        exact Fin.ext (by omega)
      have hpt : ∀ i ∈ S_pos, g (x i) ≤ g ((φ i : ℝ) * d) := by
        intro i hi
        have hi_le : i_min.1 ≤ i.1 := Finset.min'_le S_pos i hi
        have hgap := spaced_gap_of_adj_le hspaced hi_le
        have h0 : 0 ≤ (φ i : ℝ) * d := by positivity
        have hx_i : 0 ≤ x i := (Finset.mem_filter.mp hi).2
        have hge : (φ i : ℝ) * d ≤ x i := by dsimp only [φ]; linarith
        exact hg_anti h0 hx_i hge
      calc
        ∑ i ∈ S_pos, g (x i)
            ≤ ∑ i ∈ S_pos, g ((φ i : ℝ) * d) := Finset.sum_le_sum hpt
        _ = ∑ k ∈ S_pos.image φ, g ((k : ℝ) * d) := by rw [Finset.sum_image hφ_inj]
        _ ≤ ∑ k ∈ insert 0 (Finset.Icc 1 n), g ((k : ℝ) * d) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hg_nonneg _)
              intro k hk
              rw [Finset.mem_image] at hk
              rcases hk with ⟨i, _, rfl⟩
              rw [Finset.mem_insert, Finset.mem_Icc]
              have hi_lt := i.2
              dsimp only [φ]
              omega
        _ = g 0 + ∑ k ∈ Finset.Icc 1 n, g ((k : ℝ) * d) := by
              rw [Finset.sum_insert (by simp [Finset.mem_Icc])]
              simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, g ((k : ℝ) * d) :=
        Finset.sum_nonneg (fun _ _ => hg_nonneg _)
      linarith [hg_nonneg 0]
  -- Bound `S_neg` symmetrically via `i_max := S_neg.max'`
  have hneg_bound : ∑ i ∈ S_neg, g (x i) ≤ g 0 + ∑ k ∈ Finset.Icc 1 n, g ((k : ℝ) * d) := by
    by_cases hne : S_neg.Nonempty
    · let i_max := S_neg.max' hne
      have hi_max_neg : x i_max < 0 := (Finset.mem_filter.mp (Finset.max'_mem S_neg hne)).2
      let ψ : Fin n → ℕ := fun i => i_max.1 - i.1
      have hψ_inj : Set.InjOn ψ ↑S_neg := by
        intro i hi j hj heq
        have hi_le : i.1 ≤ i_max.1 := Finset.le_max' S_neg i hi
        have hj_le : j.1 ≤ i_max.1 := Finset.le_max' S_neg j hj
        dsimp only [ψ] at heq
        exact Fin.ext (by omega)
      have hpt : ∀ i ∈ S_neg, g (x i) ≤ g ((ψ i : ℝ) * d) := by
        intro i hi
        have hi_le : i.1 ≤ i_max.1 := Finset.le_max' S_neg i hi
        have hgap := spaced_gap_of_adj_le hspaced hi_le
        have h0 : 0 ≤ (ψ i : ℝ) * d := by positivity
        have hx_i : x i < 0 := (Finset.mem_filter.mp hi).2
        have hge : (ψ i : ℝ) * d ≤ -x i := by dsimp only [ψ]; linarith
        rw [← hg_even (x i)]
        exact hg_anti h0 (show (0 : ℝ) ≤ -x i by linarith) hge
      calc
        ∑ i ∈ S_neg, g (x i)
            ≤ ∑ i ∈ S_neg, g ((ψ i : ℝ) * d) := Finset.sum_le_sum hpt
        _ = ∑ k ∈ S_neg.image ψ, g ((k : ℝ) * d) := by rw [Finset.sum_image hψ_inj]
        _ ≤ ∑ k ∈ insert 0 (Finset.Icc 1 n), g ((k : ℝ) * d) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hg_nonneg _)
              intro k hk
              rw [Finset.mem_image] at hk
              rcases hk with ⟨i, _, rfl⟩
              rw [Finset.mem_insert, Finset.mem_Icc]
              have hmax_lt := i_max.2
              dsimp only [ψ]
              omega
        _ = g 0 + ∑ k ∈ Finset.Icc 1 n, g ((k : ℝ) * d) := by
              rw [Finset.sum_insert (by simp [Finset.mem_Icc])]
              simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, g ((k : ℝ) * d) :=
        Finset.sum_nonneg (fun _ _ => hg_nonneg _)
      linarith [hg_nonneg 0]
  rw [hsplit]
  linarith [hpos_bound, hneg_bound]

/-- Truncated cosine Fourier series `F(z) = ∑_{m=0}^N a_m cos(2 π₀ m z / d)`
(`W1826` §3 Eq. (8) & line 146, parameterized by the half-period constant `π₀ : ℝ`). -/
noncomputable def cosineSeries (π₀ : ℝ) (N : ℕ) (a : ℕ → ℝ) (d z : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), a m * Real.cos (2 * π₀ * (m : ℝ) * z / d)

/-- Value of `cosineSeries` at `z = 0` is `∑_{m=0}^N a_m`. -/
theorem cosineSeries_at_zero (π₀ : ℝ) (N : ℕ) (a : ℕ → ℝ) (d : ℝ) :
    cosineSeries π₀ N a d 0 = ∑ m ∈ Finset.range (N + 1), a m := by
  unfold cosineSeries
  simp [Real.cos_zero]

/-- **Positive-Fourier Cosine Series Maximum at Zero (`W1826` §3 line 146)**: any finite cosine
series with nonnegative coefficients `a_m ≥ 0` attains its global maximum over `ℝ` at `z = 0`. -/
theorem cosineSeries_le_at_zero (π₀ : ℝ) (N : ℕ) {a : ℕ → ℝ}
    (ha : ∀ m ∈ Finset.range (N + 1), 0 ≤ a m) (d z : ℝ) :
    cosineSeries π₀ N a d z ≤ cosineSeries π₀ N a d 0 := by
  rw [cosineSeries_at_zero]
  unfold cosineSeries
  refine Finset.sum_le_sum ?_
  intro m hm
  calc
    a m * Real.cos (2 * π₀ * (m : ℝ) * z / d)
        ≤ a m * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) (ha m hm)
    _ = a m := mul_one _

/-- Truncated Poisson-resummed periodized Gaussian Fourier series of `W1826` §3 Eq. (8):
`(1 / d) * ∑_{m = -N}^N exp(-2 π₀^2 s_0^2 m^2 / d^2) cos(2 π₀ m z / d)` (holding for any half-period
angular scale `π₀ : ℝ`, in particular `π`). -/
noncomputable def periodizedGaussianFourier (π₀ s₀ d : ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  (1 / d) *
    ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Real.exp (-2 * π₀ ^ 2 * s₀ ^ 2 * (m : ℝ) ^ 2 / d ^ 2) *
        Real.cos (2 * π₀ * (m : ℝ) * z / d)

/-- Folded one-sided cosine-series representation of `periodizedGaussianFourier`. -/
theorem periodizedGaussianFourier_eq_folded (π₀ s₀ d : ℝ) (N : ℕ) (z : ℝ) :
    periodizedGaussianFourier π₀ s₀ d N z =
      (1 / d) *
        (1 + 2 * ∑ m ∈ Finset.Icc 1 N,
          Real.exp (-2 * π₀ ^ 2 * s₀ ^ 2 * (m : ℝ) ^ 2 / d ^ 2) *
            Real.cos (2 * π₀ * (m : ℝ) * z / d)) := by
  unfold periodizedGaussianFourier
  congr 1
  induction N with
  | zero =>
    have h0 : (Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ) : Finset ℤ) = {0} := by decide
    have h1 : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by decide
    rw [h0, h1, Finset.sum_singleton, Finset.sum_empty]
    simp [Real.cos_zero]
  | succ n ih =>
    have hdecomp :
        Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
          insert (-((n + 1 : ℕ) : ℤ))
            (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (-((n + 1 : ℕ) : ℤ)) ∉
        insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hdecomp, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
    have hIcc_succ : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot3 : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc_succ, Finset.sum_insert hnot3]
    have hsym_cos :
        Real.cos (2 * π₀ * (((-((n + 1 : ℕ) : ℤ)) : ℤ) : ℝ) * z / d) =
          Real.cos (2 * π₀ * ((n + 1 : ℕ) : ℝ) * z / d) := by
      have harg :
          2 * π₀ * (((-((n + 1 : ℕ) : ℤ)) : ℤ) : ℝ) * z / d =
            -(2 * π₀ * ((n + 1 : ℕ) : ℝ) * z / d) := by
        push_cast; ring
      rw [harg, Real.cos_neg]
    have hsym_sq :
        (((-((n + 1 : ℕ) : ℤ)) : ℤ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; ring
    have hcast_pos : ((((n + 1 : ℕ) : ℤ) : ℝ)) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hsym_cos, hsym_sq, hcast_pos]
    ring

/-- **Periodized Gaussian Fourier Maximum at Zero (`W1826` §3 Eq. (8))**: for every `0 < d`,
`π₀, s₀ : ℝ`, truncation `N : ℕ`, and shift `z : ℝ`,
`periodizedGaussianFourier π₀ s₀ d N z ≤ periodizedGaussianFourier π₀ s₀ d N 0`. -/
theorem periodizedGaussianFourier_le_at_zero (π₀ s₀ : ℝ) {d : ℝ} (hd : 0 < d) (N : ℕ) (z : ℝ) :
    periodizedGaussianFourier π₀ s₀ d N z ≤ periodizedGaussianFourier π₀ s₀ d N 0 := by
  unfold periodizedGaussianFourier
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum ?_
  intro m _
  have hexp : 0 ≤ Real.exp (-2 * π₀ ^ 2 * s₀ ^ 2 * (m : ℝ) ^ 2 / d ^ 2) :=
    Real.exp_nonneg _
  have hcos : Real.cos (2 * π₀ * (m : ℝ) * z / d) ≤
      Real.cos (2 * π₀ * (m : ℝ) * 0 / d) := by
    simpa [Real.cos_zero] using Real.cos_le_one (2 * π₀ * (m : ℝ) * z / d)
  exact mul_le_mul_of_nonneg_left hcos hexp

/-- Full-box lower multiplier `(3 / 2) * ln(3) * (27 / 32)` of `W1826` §1 Eq. (3). -/
noncomputable def fullBoxLowerConst : ℝ :=
  (3 / 2 : ℝ) * Real.log 3 * (27 / 32 : ℝ)

/-- Full-box upper multiplier `(3 / 2) * ln(3)` of `W1826` §1 Eq. (3). -/
noncomputable def fullBoxUpperConst : ℝ :=
  (3 / 2 : ℝ) * Real.log 3

/-- Narrow-window `[3/4, 25/32]` lower multiplier `ln(3) / ln(100 / 81)` of `W1826` §1 Eq. (3). -/
noncomputable def narrowBoxLowerConst : ℝ :=
  Real.log 3 / Real.log (100 / 81 : ℝ)

/-- Narrow-window `[3/4, 25/32]` upper multiplier `25 * ln(3)` of `W1826` §1 Eq. (3). -/
noncomputable def narrowBoxUpperConst : ℝ :=
  (25 : ℝ) * Real.log 3

/-- **Full-Box `1.390` Lower Bound (`W1826` §1 Eq. (3) & line 56)**:
`139 / 100 < (3 / 2) * Real.log 3 * (27 / 32)` (in fact `139043 / 100000 < fullBoxLowerConst`). -/
theorem fullBox_lower_gt_139_div_100 :
    (139 / 100 : ℝ) < fullBoxLowerConst ∧
      (139043 / 100000 : ℝ) < fullBoxLowerConst := by
  unfold fullBoxLowerConst
  have hl3 := Collatz.Cycles.log_three_gt
  constructor <;> linarith

/-- Strict ordering `fullBoxLowerConst < fullBoxUpperConst < 1648 / 1000`. -/
theorem fullBox_lower_lt_upper :
    fullBoxLowerConst < fullBoxUpperConst ∧ fullBoxUpperConst < (1648 / 1000 : ℝ) := by
  unfold fullBoxLowerConst fullBoxUpperConst
  have hl3_gt := Collatz.Cycles.log_three_gt
  have hl3_lt := Collatz.Cycles.log_three_lt
  constructor <;> linarith

/-- **Full-Box Constant Bracket (`W1826` §1 Eq. (3), line 50)**: for every escape density `e ≥ 0`,
`(139 / 100) * e ≤ fullBoxLowerConst * e ≤ fullBoxUpperConst * e`. -/
theorem fullBox_constants_bracket {e : ℝ} (he : 0 ≤ e) :
    (139 / 100 : ℝ) * e ≤ fullBoxLowerConst * e ∧
      fullBoxLowerConst * e ≤ fullBoxUpperConst * e := by
  refine ⟨mul_le_mul_of_nonneg_right (le_of_lt fullBox_lower_gt_139_div_100.1) he,
    mul_le_mul_of_nonneg_right (le_of_lt fullBox_lower_lt_upper.1) he⟩

/-- Elementary enclosure `1 / 5 ≤ Real.log (100 / 81) ≤ 2 / 9` via `100 / 81 = (10 / 9)^2` and
`Real.log x ≤ x - 1`. -/
theorem log_100_div_81_bounds :
    (1 / 5 : ℝ) ≤ Real.log (100 / 81 : ℝ) ∧ Real.log (100 / 81 : ℝ) ≤ (2 / 9 : ℝ) := by
  have hsq : (100 / 81 : ℝ) = (10 / 9 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog_sq : Real.log (100 / 81 : ℝ) = 2 * Real.log (10 / 9 : ℝ) := by
    rw [hsq, Real.log_pow]; norm_num
  have hupper : Real.log (10 / 9 : ℝ) ≤ (1 / 9 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (x := (10 / 9 : ℝ)) (by norm_num)
    linarith
  have hlower : (1 / 10 : ℝ) ≤ Real.log (10 / 9 : ℝ) := by
    have hinv : ((10 / 9 : ℝ))⁻¹ = (9 / 10 : ℝ) := by norm_num
    have h := Real.log_le_sub_one_of_pos (x := (9 / 10 : ℝ)) (by norm_num)
    have hneg : Real.log (9 / 10 : ℝ) = -Real.log (10 / 9 : ℝ) := by
      rw [← hinv, Real.log_inv]
    linarith
  rw [hlog_sq]
  constructor <;> linarith

/-- **Narrow-Window `[3/4, 25/32]` Constant Bracket (`W1826` §1 Eq. (3), lines 51–52 & §4 line 185)**:
 verifies the arc-ratio arithmetic `(25 / 24) * (32 / 27) = 100 / 81`, `(25 / 32) / (25 / 32 - 3 / 4) = 25`,
`494 / 100 < narrowBoxLowerConst < narrowBoxUpperConst`, and
`narrowBoxLowerConst * e ≤ narrowBoxUpperConst * e` for `e ≥ 0`. -/
theorem narrowBox_constants_bracket {e : ℝ} (he : 0 ≤ e) :
    ((25 / 24 : ℝ) * (32 / 27 : ℝ) = (100 / 81 : ℝ)) ∧
      ((25 / 32 : ℝ) / ((25 / 32 : ℝ) - (3 / 4 : ℝ)) = (25 : ℝ)) ∧
      (494 / 100 : ℝ) < narrowBoxLowerConst ∧
      narrowBoxLowerConst < narrowBoxUpperConst ∧
      narrowBoxLowerConst * e ≤ narrowBoxUpperConst * e := by
  unfold narrowBoxLowerConst narrowBoxUpperConst
  have hbounds := log_100_div_81_bounds
  have hl3_gt := Collatz.Cycles.log_three_gt
  have hl3_lt := Collatz.Cycles.log_three_lt
  have hlog_pos : 0 < Real.log (100 / 81 : ℝ) := by linarith
  have hdiv_lo : (9 / 2 : ℝ) * Real.log 3 ≤ Real.log 3 / Real.log (100 / 81 : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    nlinarith [hbounds.2, hl3_gt]
  have hdiv_hi : Real.log 3 / Real.log (100 / 81 : ℝ) ≤ (5 : ℝ) * Real.log 3 := by
    rw [div_le_iff₀ hlog_pos]
    nlinarith [hbounds.1, hl3_gt]
  have hgt_494 : (494 / 100 : ℝ) < Real.log 3 / Real.log (100 / 81 : ℝ) := by
    linarith
  have hlt_25 : Real.log 3 / Real.log (100 / 81 : ℝ) < (25 : ℝ) * Real.log 3 := by
    linarith
  refine ⟨by norm_num, by norm_num, hgt_494, hlt_25,
    mul_le_mul_of_nonneg_right (le_of_lt hlt_25) he⟩

/-! ## Section 5 (§5): In-Kernel `decide +kernel` Certificates & Exact `B = 7` / Cycle Evaluations -/

/-- Decidable test whether `y` is reached from `x` in `1..D` steps of `f : ℕ → ℕ`. -/
def reachesWithinBool (D : ℕ) (f : ℕ → ℕ) (x y : ℕ) : Bool :=
  (List.range D).any (fun k => decide (f^[k + 1] x = y))

lemma reachesWithinBool_eq_true_iff (D : ℕ) (f : ℕ → ℕ) (x y : ℕ) :
    reachesWithinBool D f x y = true ↔ ∃ j ∈ Finset.Icc 1 D, f^[j] x = y := by
  unfold reachesWithinBool
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, Finset.mem_Icc]
  constructor
  · rintro ⟨k, hk, heq⟩
    exact ⟨k + 1, ⟨by omega, by omega⟩, heq⟩
  · rintro ⟨j, ⟨hj1, hjD⟩, heq⟩
    refine ⟨j - 1, by omega, ?_⟩
    have hj : j - 1 + 1 = j := by omega
    rw [hj]
    exact heq

/-- Symmetric conflict predicate for `D`-step no-return packing. -/
def symConflictBool (D : ℕ) (f : ℕ → ℕ) (u v : ℕ) : Bool :=
  reachesWithinBool D f u v || reachesWithinBool D f v u

/-- Fuel-indexed structural branch-and-bound maximum independent-set weight solver on a
duplicate-free vertex list (`W1826` §5 lines 228–263). Using structural recursion on `fuel : ℕ`
avoids `WellFounded.fix` during in-kernel `decide +kernel` reduction while computing the exact
branch-and-bound maximum whenever `L.length ≤ fuel`. -/
def branchPackingListAux (symAdj : ℕ → ℕ → Bool) (w : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, x :: rest =>
      Nat.max (branchPackingListAux symAdj w n rest)
        (w x + branchPackingListAux symAdj w n (rest.filter (fun y => !symAdj x y)))

/-- Sound branch-and-bound maximum independent-set weight solver on a duplicate-free vertex list
(`W1826` §5 lines 228–263). -/
def branchPackingList (symAdj : ℕ → ℕ → Bool) (w : ℕ → ℕ) (L : List ℕ) : ℕ :=
  branchPackingListAux symAdj w L.length L

private lemma sum_le_branchPackingListAux (symAdj : ℕ → ℕ → Bool) (w : ℕ → ℕ) :
    ∀ (n : ℕ) (L : List ℕ), L.length ≤ n → L.Nodup → ∀ (E : Finset ℕ),
      (∀ y ∈ E, y ∈ L) →
      (∀ u ∈ E, ∀ v ∈ E, symAdj u v = false) →
      ∑ y ∈ E, w y ≤ branchPackingListAux symAdj w n L := by
  intro n
  induction n with
  | zero =>
    intro L hlen _ E hsub _
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    have hE : E = ∅ := by
      ext y
      simp only [Finset.notMem_empty, iff_false]
      intro hy
      nomatch hsub y hy
    rw [hE, Finset.sum_empty]
    exact Nat.zero_le _
  | succ n ih =>
    intro L hlen hnd E hsub hfree
    cases L with
    | nil =>
      have hE : E = ∅ := by
        ext y
        simp only [Finset.notMem_empty, iff_false]
        intro hy
        nomatch hsub y hy
      rw [hE, Finset.sum_empty]
      exact Nat.zero_le _
    | cons x rest =>
      simp only [List.length_cons] at hlen
      have hlen_rest : rest.length ≤ n := by omega
      rw [List.nodup_cons] at hnd
      simp only [branchPackingListAux]
      by_cases hx : x ∈ E
      · let E' := E.erase x
        have hsum : ∑ y ∈ E, w y = w x + ∑ y ∈ E', w y := by
          rw [← Finset.add_sum_erase E w hx]
        have hsub' : ∀ y ∈ E', y ∈ rest.filter (fun z => !symAdj x z) := by
          intro y hy
          rw [Finset.mem_erase] at hy
          have hmem := hsub y hy.2
          rw [List.mem_cons] at hmem
          have hy_rest : y ∈ rest := hmem.resolve_left hy.1
          rw [List.mem_filter]
          refine ⟨hy_rest, ?_⟩
          rw [hfree x hx y hy.2]
          rfl
        have hfree' : ∀ u ∈ E', ∀ v ∈ E', symAdj u v = false := by
          intro u hu v hv
          exact hfree u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
        have hlen_filt : (rest.filter (fun z => !symAdj x z)).length ≤ n :=
          le_trans (List.length_filter_le _ _) hlen_rest
        have hih := ih (rest.filter (fun z => !symAdj x z)) hlen_filt (hnd.2.filter _)
          E' hsub' hfree'
        rw [hsum]
        exact le_trans (Nat.add_le_add_left hih (w x)) (Nat.le_max_right _ _)
      · have hsub' : ∀ y ∈ E, y ∈ rest := by
          intro y hy
          have hmem := hsub y hy
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | hrest
          · exact False.elim (hx hy)
          · exact hrest
        have hih := ih rest hlen_rest hnd.2 E hsub' hfree
        exact le_trans hih (Nat.le_max_left _ _)

/-- **Soundness Upper Bound for `branchPackingList`**: for any duplicate-free list `L` containing
every vertex of a conflict-free finite set `E`, `∑_{y ∈ E} w y ≤ branchPackingList symAdj w L`. -/
theorem sum_le_branchPackingList (symAdj : ℕ → ℕ → Bool) (w : ℕ → ℕ)
    (L : List ℕ) (hnd : L.Nodup) (E : Finset ℕ)
    (hsub : ∀ y ∈ E, y ∈ L)
    (hfree : ∀ u ∈ E, ∀ v ∈ E, symAdj u v = false) :
    ∑ y ∈ E, w y ≤ branchPackingList symAdj w L :=
  sum_le_branchPackingListAux symAdj w L.length L le_rfl hnd E hsub hfree

/-- Packing solver removing self-return vertices before running `branchPackingList`
(`W1826` §5 lines 230–263). -/
def packingSolver (D : ℕ) (f : ℕ → ℕ) (w : ℕ → ℕ) (verts : List ℕ) : ℕ :=
  let keep := verts.filter (fun x => !reachesWithinBool D f x x)
  branchPackingList (symConflictBool D f) w keep

/-- Bridge theorem certifying exact real `maxPacking` from `packingSolver` + an explicit witness
`E_wit`. -/
theorem maxPacking_eq_of_solver_and_witness (D : ℕ) (f : ℕ → ℕ) (w : ℕ → ℕ)
    (verts : List ℕ) (hnd : verts.Nodup) (E_wit : Finset ℕ) (K : ℕ)
    (hsub_wit : E_wit ⊆ verts.toFinset)
    (hadm_wit : IsNoReturnFinset D f E_wit)
    (hwit_sum : ∑ x ∈ E_wit, w x = K)
    (hsolver : packingSolver D f w verts = K) :
    maxPacking D f (fun x => (w x : ℝ)) verts.toFinset = (K : ℝ) := by
  apply le_antisymm
  · unfold maxPacking
    apply Finset.max'_le
    intro v hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨E, hE, rfl⟩
    rw [admissibleSubsets, Finset.mem_filter, Finset.mem_powerset] at hE
    rcases hE with ⟨hE_sub, hE_adm⟩
    let keep := verts.filter (fun x => !reachesWithinBool D f x x)
    have hE_keep : ∀ y ∈ E, y ∈ keep := by
      intro y hy
      have hy_v : y ∈ verts := List.mem_toFinset.mp (hE_sub hy)
      rw [List.mem_filter]
      refine ⟨hy_v, ?_⟩
      cases hbool : reachesWithinBool D f y y with
      | false => rfl
      | true =>
        rcases (reachesWithinBool_eq_true_iff D f y y).mp hbool with ⟨j, hj, heq⟩
        exact False.elim (hE_adm y hy j hj (heq.symm ▸ hy))
    have hE_free : ∀ u ∈ E, ∀ v ∈ E, symConflictBool D f u v = false := by
      intro u hu v hv
      unfold symConflictBool
      rw [Bool.or_eq_false_iff]
      constructor
      · cases hb : reachesWithinBool D f u v with
        | false => rfl
        | true =>
          rcases (reachesWithinBool_eq_true_iff D f u v).mp hb with ⟨j, hj, heq⟩
          exact False.elim (hE_adm u hu j hj (heq.symm ▸ hv))
      · cases hb : reachesWithinBool D f v u with
        | false => rfl
        | true =>
          rcases (reachesWithinBool_eq_true_iff D f v u).mp hb with ⟨j, hj, heq⟩
          exact False.elim (hE_adm v hv j hj (heq.symm ▸ hu))
    have hnat : ∑ y ∈ E, w y ≤ K := by
      rw [← hsolver]
      unfold packingSolver
      exact sum_le_branchPackingList (symConflictBool D f) w keep (hnd.filter _) E hE_keep hE_free
    have hcast : (∑ y ∈ E, (w y : ℝ)) = ((∑ y ∈ E, w y : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast]
    exact_mod_cast hnat
  · have hlo := le_maxPacking_of_isNoReturnFinset (p := fun x => (w x : ℝ)) hsub_wit hadm_wit
    have hcast : (∑ x ∈ E_wit, (w x : ℝ)) = ((∑ x ∈ E_wit, w x : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, hwit_sum] at hlo
    exact hlo

/-- Lookup weight in an association list `hist : List (ℕ × ℕ)`. -/
def histWeight (hist : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  match hist.find? (fun p => p.1 == x) with
  | some (_, c) => c
  | none => 0

/-- Insert / accumulate `(y, c)` in a key-sorted histogram `List (ℕ × ℕ)`. -/
def addToSortedHist (y c : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(y, c)]
  | (x, w) :: rest =>
      if y < x then (y, c) :: (x, w) :: rest
      else if y == x then (x, w + c) :: rest
      else (x, w) :: addToSortedHist y c rest

/-- Advance a histogram one step under `f : ℕ → ℕ` (`W1826` §5 lines 320–324). -/
def stepHist (f : ℕ → ℕ) (hist : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  hist.foldl (fun acc p => addToSortedHist (f p.1) p.2 acc) []

/-- Evolve a histogram `t` steps under `f : ℕ → ℕ`. -/
def evolveHist (f : ℕ → ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, hist => hist
  | t + 1, hist => evolveHist f t (stepHist f hist)

/-- Total mass of a histogram `List (ℕ × ℕ)`. -/
def histTotal (hist : List (ℕ × ℕ)) : ℕ :=
  hist.foldl (fun acc p => acc + p.2) 0

/-- Flow lookup for a sparse integer flow edge list `List (ℕ × ℕ × ℕ)`. -/
def flowLookup (edges : List (ℕ × ℕ × ℕ)) (u v : ℕ) : ℕ :=
  edges.foldl (fun acc e => if e.1 == u && e.2.1 == v then acc + e.2.2 else acc) 0

/-- Decidable validity check for an integer `D`-step positive-advance flow edge list on `verts`. -/
def checkIntFlowBool (D : ℕ) (f : ℕ → ℕ) (w : ℕ → ℕ) (verts : List ℕ)
    (edges : List (ℕ × ℕ × ℕ)) : Bool :=
  edges.all (fun e =>
    decide (e.1 ∈ verts) && decide (e.2.1 ∈ verts) && reachesWithinBool D f e.1 e.2.1) &&
  verts.all (fun x =>
    decide ((verts.foldl (fun acc y => acc + flowLookup edges x y) 0) ≤ w x)) &&
  verts.all (fun y =>
    decide ((verts.foldl (fun acc x => acc + flowLookup edges x y) 0) ≤ w y))

/-- Unmatched integer mass `(∑_{x ∈ verts} w x) - (∑_{(u,v) ∈ verts × verts} flow u v)`. -/
def intUnmatched (w : ℕ → ℕ) (verts : List ℕ) (edges : List (ℕ × ℕ × ℕ)) : ℕ :=
  let totW := verts.foldl (fun acc x => acc + w x) 0
  let totF := verts.foldl (fun acc x =>
    acc + verts.foldl (fun acc2 y => acc2 + flowLookup edges x y) 0) 0
  totW - totF

/-- Integer defect `(∑_{x ∈ S} w x) - (∑_{x ∈ preimage} w x)` (truncated at `0` in `ℤ`). -/
def intDefect (D : ℕ) (f : ℕ → ℕ) (w : ℕ → ℕ) (verts S : List ℕ) : ℤ :=
  let wS : ℤ := S.foldl (fun acc x => acc + (w x : ℤ)) 0
  let pre := verts.filter (fun x => S.any (fun y => reachesWithinBool D f x y))
  let wP : ℤ := pre.foldl (fun acc x => acc + (w x : ℤ)) 0
  wS - wP

/-- Exhaustive subset brute-force `(K_D, M_D)` solver matching `brute(p, arcs)` of `W1826` §5
lines 304–315. -/
def brutePackingAndDefect (D : ℕ) (f : ℕ → ℕ) (w : ℕ → ℕ) (verts : List ℕ) : ℕ × ℤ :=
  verts.sublists.foldl (fun (best : ℕ × ℤ) S =>
    let pre := verts.filter (fun x => S.any (fun y => reachesWithinBool D f x y))
    let vNat : ℕ := S.foldl (fun acc x => acc + w x) 0
    let pInt : ℤ := pre.foldl (fun acc x => acc + (w x : ℤ)) 0
    let adm : Bool := !(S.any (fun x => decide (x ∈ pre)))
    let bestK := if adm then Nat.max best.1 vNat else best.1
    let bestM := max best.2 ((vNat : ℤ) - pInt)
    (bestK, bestM)) (0, 0)

lemma foldl_add_eq_sum_toFinset {β : Type*} [AddCommMonoid β] (g : ℕ → β) :
    ∀ (L : List ℕ), L.Nodup → ∀ (init : β),
      L.foldl (fun acc x => acc + g x) init = init + ∑ x ∈ L.toFinset, g x
  | [], _, init => by simp
  | x :: rest, hnd, init => by
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.toFinset_cons]
      rw [foldl_add_eq_sum_toFinset g rest hnd.2 (init + g x)]
      have hx : x ∉ rest.toFinset := by
        simpa [List.mem_toFinset] using hnd.1
      rw [Finset.sum_insert hx, add_assoc]

/-- Soundness bridge from `checkIntFlowBool = true` to `IsValidAdvanceFlow` and exact
`unmatchedMass`. -/
lemma isValidAdvanceFlow_of_checkIntFlowBool {D : ℕ} {f : ℕ → ℕ} {w : ℕ → ℕ}
    {verts : List ℕ} (hnd : verts.Nodup) {edges : List (ℕ × ℕ × ℕ)}
    (hchk : checkIntFlowBool D f w verts edges = true) :
    let π : ℕ × ℕ → ℝ := fun p => (flowLookup edges p.1 p.2 : ℝ)
    IsValidAdvanceFlow D f (fun x => (w x : ℝ)) verts.toFinset π ∧
      unmatchedMass (fun x => (w x : ℝ)) verts.toFinset π =
        (intUnmatched w verts edges : ℝ) := by
  unfold checkIntFlowBool at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hedges, hrows⟩, hcols⟩
  let π : ℕ × ℕ → ℝ := fun p => (flowLookup edges p.1 p.2 : ℝ)
  have hrow_nat : ∀ x ∈ verts, ∑ y ∈ verts.toFinset, flowLookup edges x y ≤ w x := by
    intro x hx
    have hr := hrows x hx
    rw [foldl_add_eq_sum_toFinset (fun y => flowLookup edges x y) verts hnd 0, zero_add] at hr
    exact hr
  have hcol_nat : ∀ y ∈ verts, ∑ x ∈ verts.toFinset, flowLookup edges x y ≤ w y := by
    intro y hy
    have hc := hcols y hy
    rw [foldl_add_eq_sum_toFinset (fun x => flowLookup edges x y) verts hnd 0, zero_add] at hc
    exact hc
  have hvalid : IsValidAdvanceFlow D f (fun x => (w x : ℝ)) verts.toFinset π := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x _ y _
      dsimp only [π]; positivity
    · intro x _ y _ hpos
      dsimp only [π] at hpos
      have hpos_nat : 0 < flowLookup edges x y := by exact_mod_cast hpos
      -- If `flowLookup edges x y > 0`, some edge in `edges` has endpoints `(x, y)`
      have hex : ∃ e ∈ edges, e.1 = x ∧ e.2.1 = y := by
        by_contra hno
        push Not at hno
        have hzero : ∀ init : ℕ,
            edges.foldl (fun acc e => if e.1 == x && e.2.1 == y then acc + e.2.2 else acc) init =
              init := by
          have hgen : ∀ (L : List (ℕ × ℕ × ℕ)),
              (∀ e ∈ L, e.1 = x → e.2.1 ≠ y) →
              ∀ init : ℕ,
                L.foldl (fun acc e => if e.1 == x && e.2.1 == y then acc + e.2.2 else acc) init =
                  init := by
            intro L
            induction L with
            | nil => intro _ init; rfl
            | cons e tl ih =>
              intro hL init
              simp only [List.foldl_cons]
              have hcond : (e.1 == x && e.2.1 == y) = false := by
                rw [Bool.and_eq_false_iff]
                by_cases h1 : e.1 = x
                · right
                  have h2 := hL e List.mem_cons_self h1
                  exact beq_false_of_ne h2
                · left
                  exact beq_false_of_ne h1
              rw [hcond]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih (fun e' he' => hL e' (List.mem_cons_of_mem _ he')) init
          exact hgen edges hno
        unfold flowLookup at hpos_nat
        rw [hzero 0] at hpos_nat
        omega
      rcases hex with ⟨e, he_mem, rfl, rfl⟩
      have hreach := (hedges e he_mem).2
      exact (reachesWithinBool_eq_true_iff D f e.1 e.2.1).mp hreach
    · intro x hx
      rw [List.mem_toFinset] at hx
      have hr := hrow_nat x hx
      dsimp only [π]
      have hcast :
          (∑ y ∈ verts.toFinset, (flowLookup edges x y : ℝ)) =
            ((∑ y ∈ verts.toFinset, flowLookup edges x y : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      exact_mod_cast hr
    · intro y hy
      rw [List.mem_toFinset] at hy
      have hc := hcol_nat y hy
      dsimp only [π]
      have hcast :
          (∑ x ∈ verts.toFinset, (flowLookup edges x y : ℝ)) =
            ((∑ x ∈ verts.toFinset, flowLookup edges x y : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      exact_mod_cast hc
  refine ⟨hvalid, ?_⟩
  unfold unmatchedMass intUnmatched
  dsimp only [π]
  have htotW :
      verts.foldl (fun acc x => acc + w x) 0 = ∑ x ∈ verts.toFinset, w x := by
    rw [foldl_add_eq_sum_toFinset w verts hnd 0, zero_add]
  have htotF :
      verts.foldl (fun acc x =>
        acc + verts.foldl (fun acc2 y => acc2 + flowLookup edges x y) 0) 0 =
        ∑ x ∈ verts.toFinset, ∑ y ∈ verts.toFinset, flowLookup edges x y := by
    rw [foldl_add_eq_sum_toFinset
      (fun x => verts.foldl (fun acc2 y => acc2 + flowLookup edges x y) 0) verts hnd 0, zero_add]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [foldl_add_eq_sum_toFinset (fun y => flowLookup edges x y) verts hnd 0, zero_add]
  have hle_tot :
      ∑ x ∈ verts.toFinset, ∑ y ∈ verts.toFinset, flowLookup edges x y ≤
        ∑ x ∈ verts.toFinset, w x :=
    Finset.sum_le_sum (fun x hx => hrow_nat x (List.mem_toFinset.mp hx))
  rw [htotW, htotF, Nat.cast_sub hle_tot]
  push_cast
  rfl

/-- Bridge theorem certifying exact real `maxDefect` and minimum `unmatchedMass` from an integer
flow witness `edges` and cut witness `S_wit`. -/
theorem maxDefect_eq_of_flow_and_witness (D : ℕ) (f : ℕ → ℕ) (w : ℕ → ℕ)
    (verts : List ℕ) (hnd : verts.Nodup) (S_wit : List ℕ) (hSnd : S_wit.Nodup)
    (hSsub : ∀ x ∈ S_wit, x ∈ verts)
    (edges : List (ℕ × ℕ × ℕ)) (M : ℕ)
    (hchk : checkIntFlowBool D f w verts edges = true)
    (hunm : intUnmatched w verts edges = M)
    (hdef : intDefect D f w verts S_wit = (M : ℤ)) :
    maxDefect D f (fun x => (w x : ℝ)) verts.toFinset = (M : ℝ) ∧
      ∃ π : ℕ × ℕ → ℝ,
        IsValidAdvanceFlow D f (fun x => (w x : ℝ)) verts.toFinset π ∧
          unmatchedMass (fun x => (w x : ℝ)) verts.toFinset π = (M : ℝ) := by
  obtain ⟨hvalid, hunm_eq⟩ := isValidAdvanceFlow_of_checkIntFlowBool hnd hchk
  rw [hunm] at hunm_eq
  have hS_fin_sub : S_wit.toFinset ⊆ verts.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (hSsub x (List.mem_toFinset.mp hx))
  -- Show `defect D f (fun x => (w x : ℝ)) verts.toFinset S_wit.toFinset = intDefect ...`
  have hdef_eq :
      defect D f (fun x => (w x : ℝ)) verts.toFinset S_wit.toFinset =
        (intDefect D f w verts S_wit : ℝ) := by
    unfold defect intDefect
    let preList := verts.filter (fun x => S_wit.any (fun y => reachesWithinBool D f x y))
    have hpre_eq : preList.toFinset = preimageWithin D f S_wit.toFinset verts.toFinset := by
      ext x
      simp only [preList, List.mem_toFinset, List.mem_filter, List.any_eq_true,
        mem_preimageWithin_iff, reachesWithinBool_eq_true_iff]
      constructor
      · rintro ⟨hxv, y, hyS, j, hj, heq⟩
        exact ⟨hxv, j, hj, heq.symm ▸ hyS⟩
      · rintro ⟨hxv, j, hj, hmem⟩
        exact ⟨hxv, f^[j] x, hmem, j, hj, rfl⟩
    have hwS :
        S_wit.foldl (fun acc x => acc + (w x : ℤ)) 0 =
          ∑ x ∈ S_wit.toFinset, (w x : ℤ) := by
      rw [foldl_add_eq_sum_toFinset (fun x => (w x : ℤ)) S_wit hSnd 0, zero_add]
    have hwP :
        preList.foldl (fun acc x => acc + (w x : ℤ)) 0 =
          ∑ x ∈ preimageWithin D f S_wit.toFinset verts.toFinset, (w x : ℤ) := by
      rw [foldl_add_eq_sum_toFinset (fun x => (w x : ℤ)) preList (hnd.filter _) 0,
        zero_add, hpre_eq]
    change (∑ x ∈ S_wit.toFinset, (w x : ℝ)) -
        (∑ x ∈ preimageWithin D f S_wit.toFinset verts.toFinset, (w x : ℝ)) =
      ((S_wit.foldl (fun acc x => acc + (w x : ℤ)) 0 -
        preList.foldl (fun acc x => acc + (w x : ℤ)) 0 : ℤ) : ℝ)
    rw [hwS, hwP]
    push_cast
    rfl
  rw [hdef] at hdef_eq
  push_cast at hdef_eq
  have hsd := strong_duality_of_flow_and_cut hvalid hS_fin_sub (by linarith)
  exact ⟨hsd.1.trans hunm_eq, _, hvalid, hunm_eq⟩

/-! ### 5.1 Directed Cycle Certificates (`size = 3..9`, `W1826` §5 lines 350–353) -/

/-- Next vertex on the directed `s`-cycle `{1, ..., s}` (`x ↦ x % s + 1`). -/
def cycleStep (s x : ℕ) : ℕ := x % s + 1

/-- Vertex weight `p(x) = x + 1` on `{1, ..., s}` (`W1826` §5 line 351). -/
def cycleWeight (x : ℕ) : ℕ := x + 1

/-- Explicit optimal flow edge list on the directed `s`-cycle `{1, ..., s}`. -/
def cycleOptFlow (s : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range s).map (fun i =>
    let x := i + 1
    (x, cycleStep s x, if x == s then 2 else x + 1))

/-- Explicit optimal defect subset `S = [2, ..., s]` on the directed `s`-cycle. -/
def cycleOptCut (s : ℕ) : List ℕ :=
  (List.range (s - 1)).map (fun i => i + 2)

/-- **Directed Cycle Replay Certificate (`size = 3..9`, `W1826` §5 lines 350–353)**:
certifies by `decide +kernel` that for every `size ∈ {3, 4, 5, 6, 7, 8, 9}`, both `packingSolver`
and primal-dual `(cycleOptFlow, cycleOptCut)` match exhaustive `brutePackingAndDefect` with exact
values `[(4, 2), (8, 3), (10, 4), (15, 5), (18, 6), (24, 7), (28, 8)]`. -/
theorem directed_cycles_3_to_9_certificate :
    let sizes : List ℕ := [3, 4, 5, 6, 7, 8, 9]
    let expected : List (ℕ × ℕ) := [(4, 2), (8, 3), (10, 4), (15, 5), (18, 6), (24, 7), (28, 8)]
    (sizes.map (fun s =>
      let verts := (List.range s).map (· + 1)
      (packingSolver 1 (cycleStep s) cycleWeight verts,
       intUnmatched cycleWeight verts (cycleOptFlow s)))) = expected ∧
    (sizes.map (fun s =>
      let verts := (List.range s).map (· + 1)
      brutePackingAndDefect 1 (cycleStep s) cycleWeight verts)) =
        expected.map (fun p => (p.1, (p.2 : ℤ))) ∧
    (sizes.all (fun s =>
      let verts := (List.range s).map (· + 1)
      checkIntFlowBool 1 (cycleStep s) cycleWeight verts (cycleOptFlow s) &&
      decide (intDefect 1 (cycleStep s) cycleWeight verts (cycleOptCut s) =
        (intUnmatched cycleWeight verts (cycleOptFlow s) : ℤ)))) = true := by
  decide +kernel

/-! ### 5.2 `B = 7` Sharp & Harmonic `Collatz.T₁` Histograms at `t = 35` (`W1826` §5 lines 316–335) -/

/-- Initial `B = 7` (`N = 128`) sharp-window histogram on `[3N/4, 25N/32) = [96, 100)`
(`W1826` §5 line 318). -/
def b7SharpInit : List (ℕ × ℕ) :=
  (List.range 4).map (fun i => (96 + i, 1))

/-- Evolved `B = 7` sharp histogram at `t = 5 * 7 = 35` steps of `Collatz.T₁`. -/
def b7SharpHist35 : List (ℕ × ℕ) :=
  [(2, 3), (283, 1)]

/-- Initial `B = 7` (`N = 128`) harmonic histogram on `(N/3, N] = [43, 128]` with integer counts
`⌊N^2 / x⌋ = 16384 / x` (`W1826` §1 line 29 & §5 lines 318–319). -/
def b7HarmonicInit : List (ℕ × ℕ) :=
  (List.range 86).map (fun i =>
    let x := 43 + i
    (x, 16384 / x))

/-- Evolved `B = 7` harmonic histogram at `t = 5 * 7 = 35` steps of `Collatz.T₁`
(`17` occupied sites, total mass `18,094`). -/
def b7HarmonicHist35 : List (ℕ × ℕ) :=
  [(1, 6551), (2, 7091), (35, 147), (283, 168), (319, 449), (479, 600),
   (638, 224), (719, 396), (866, 159), (911, 153), (1079, 393), (1619, 524),
   (1822, 230), (2308, 180), (2429, 346), (3077, 135), (3644, 348)]

/-- **Kernel Certificate for `B = 7` Sharp `Collatz.T₁` Evolution & Packing/Matching (`D = 2, 4, 8, 16`)**:
verifies `evolveHist Collatz.T₁ 35 b7SharpInit = [(2, 3), (283, 1)]` (total `4`) and
`(K_D, M_D) = (1, 1)` across `D ∈ {2, 4, 8, 16}` by both solver/flow-cut and exhaustive `brute`. -/
theorem b7_sharp_certificate :
    evolveHist Collatz.T₁ 35 b7SharpInit = b7SharpHist35 ∧
    histTotal b7SharpHist35 = 4 ∧
    (let verts : List ℕ := b7SharpHist35.map Prod.fst
     let w : ℕ → ℕ := histWeight b7SharpHist35
     ([2, 4, 8, 16].map (fun D =>
       (packingSolver D Collatz.T₁ w verts,
        intUnmatched w verts [(2, 2, 3)],
        brutePackingAndDefect D Collatz.T₁ w verts)) =
      [(1, 1, (1, 1)), (1, 1, (1, 1)), (1, 1, (1, 1)), (1, 1, (1, 1))]) ∧
     ([2, 4, 8, 16].all (fun D =>
       checkIntFlowBool D Collatz.T₁ w verts [(2, 2, 3)] &&
       decide (intDefect D Collatz.T₁ w verts [283] = 1))) = true) := by
  decide +kernel

/-- Exact real-valued `maxPacking` and `maxDefect` theorem for `B = 7` sharp at `t = 35`
across `D ∈ {2, 4, 8, 16}`. -/
theorem b7_sharp_exact_maxPacking_and_maxDefect {D : ℕ} (hD : D ∈ ([2, 4, 8, 16] : List ℕ)) :
    let Ω : Finset ℕ := (b7SharpHist35.map Prod.fst).toFinset
    let p : ℕ → ℝ := fun x => (histWeight b7SharpHist35 x : ℝ)
    maxPacking D Collatz.T₁ p Ω = 1 ∧ maxDefect D Collatz.T₁ p Ω = 1 := by
  have hnd : (b7SharpHist35.map Prod.fst).Nodup := by decide
  have hSnd : ([283] : List ℕ).Nodup := by decide
  have hSsub : ∀ x ∈ ([283] : List ℕ), x ∈ b7SharpHist35.map Prod.fst := by decide
  have hEsub : ({283} : Finset ℕ) ⊆ (b7SharpHist35.map Prod.fst).toFinset := by decide
  have hEw : ∑ x ∈ ({283} : Finset ℕ), histWeight b7SharpHist35 x = 1 := by decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · refine ⟨by
      simpa using (maxPacking_eq_of_solver_and_witness 2 Collatz.T₁ (histWeight b7SharpHist35)
        (b7SharpHist35.map Prod.fst) hnd {283} 1 hEsub (by decide +kernel) hEw (by decide +kernel)),
      by
      simpa using (maxDefect_eq_of_flow_and_witness 2 Collatz.T₁ (histWeight b7SharpHist35)
        (b7SharpHist35.map Prod.fst) hnd [283] hSnd hSsub [(2, 2, 3)] 1
        (by decide +kernel) (by decide +kernel) (by decide +kernel)).1⟩
  · refine ⟨by
      simpa using (maxPacking_eq_of_solver_and_witness 4 Collatz.T₁ (histWeight b7SharpHist35)
        (b7SharpHist35.map Prod.fst) hnd {283} 1 hEsub (by decide +kernel) hEw (by decide +kernel)),
      by
      simpa using (maxDefect_eq_of_flow_and_witness 4 Collatz.T₁ (histWeight b7SharpHist35)
        (b7SharpHist35.map Prod.fst) hnd [283] hSnd hSsub [(2, 2, 3)] 1
        (by decide +kernel) (by decide +kernel) (by decide +kernel)).1⟩
  · refine ⟨by
      simpa using (maxPacking_eq_of_solver_and_witness 8 Collatz.T₁ (histWeight b7SharpHist35)
        (b7SharpHist35.map Prod.fst) hnd {283} 1 hEsub (by decide +kernel) hEw (by decide +kernel)),
      by
      simpa using (maxDefect_eq_of_flow_and_witness 8 Collatz.T₁ (histWeight b7SharpHist35)
        (b7SharpHist35.map Prod.fst) hnd [283] hSnd hSsub [(2, 2, 3)] 1
        (by decide +kernel) (by decide +kernel) (by decide +kernel)).1⟩
  · refine ⟨by
      simpa using (maxPacking_eq_of_solver_and_witness 16 Collatz.T₁ (histWeight b7SharpHist35)
        (b7SharpHist35.map Prod.fst) hnd {283} 1 hEsub (by decide +kernel) hEw (by decide +kernel)),
      by
      simpa using (maxDefect_eq_of_flow_and_witness 16 Collatz.T₁ (histWeight b7SharpHist35)
        (b7SharpHist35.map Prod.fst) hnd [283] hSnd hSsub [(2, 2, 3)] 1
        (by decide +kernel) (by decide +kernel) (by decide +kernel)).1⟩

/-- Optimal integer `D`-step positive-advance flows for `B = 7` harmonic at `t = 35`
across `D ∈ {2, 4, 8, 16}` (`unmatched = 1086, 792, 747, 600`). -/
def b7HarmonicFlow : ℕ → List (ℕ × ℕ × ℕ)
  | 2 =>
      [(1, 2, 6551), (2, 1, 6551), (2, 2, 540), (283, 638, 168), (319, 479, 449),
       (479, 719, 396), (479, 1079, 204), (638, 319, 73), (638, 479, 151),
       (719, 1079, 189), (719, 1619, 207), (1079, 1619, 317), (1079, 2429, 76),
       (1619, 2429, 270), (1619, 3644, 254), (1822, 911, 35), (2429, 3644, 94),
       (3077, 2308, 135), (3644, 911, 118), (3644, 1822, 230)]
  | 4 =>
      [(1, 2, 6551), (2, 1, 6551), (2, 2, 540), (283, 479, 151), (283, 638, 17),
       (319, 479, 449), (479, 719, 396), (479, 1079, 91), (479, 1619, 113),
       (638, 319, 224), (719, 1079, 302), (719, 1619, 18), (719, 2429, 76),
       (1079, 1619, 393), (1619, 2429, 270), (1619, 3644, 254), (1822, 911, 35),
       (1822, 3077, 135), (2308, 866, 159), (2429, 3644, 94), (3077, 2308, 135),
       (3644, 911, 118), (3644, 1822, 230)]
  | 8 =>
      [(1, 2, 6551), (2, 1, 6551), (2, 2, 540), (283, 319, 168), (319, 479, 449),
       (479, 719, 396), (479, 1079, 204), (638, 319, 224), (719, 1079, 189),
       (719, 1619, 207), (1079, 1619, 317), (1079, 2429, 76), (1619, 2429, 270),
       (1619, 3644, 254), (1822, 911, 153), (2308, 866, 159), (2429, 1822, 197),
       (2429, 3644, 94), (3644, 1822, 33), (3644, 2308, 180), (3644, 3077, 135)]
  | _ =>
      [(1, 2, 6551), (2, 1, 6551), (2, 2, 540), (283, 319, 168), (319, 479, 449),
       (479, 719, 396), (479, 1079, 204), (638, 319, 224), (719, 1079, 189),
       (719, 1619, 207), (1079, 1619, 317), (1079, 2429, 76), (1619, 2429, 270),
       (1619, 3644, 254), (1822, 911, 104), (1822, 3077, 126), (2308, 35, 147),
       (2308, 866, 27), (2429, 911, 22), (2429, 1822, 230), (2429, 3644, 94),
       (3644, 866, 132), (3644, 911, 27), (3644, 2308, 180), (3644, 3077, 9)]

/-- Optimal Hall defect witness subsets `S_D` for `B = 7` harmonic across `D ∈ {2, 4, 8, 16}`. -/
def b7HarmonicCut : ℕ → List ℕ
  | 2 => [35, 283, 319, 479, 638, 866, 2308, 3077]
  | 4 => [35, 283, 319, 479, 638, 2308]
  | 8 => [35, 283, 319, 479, 638]
  | _ => [283, 319, 479, 638]

/-- Optimal `D`-step no-return witness subsets `E_D` for `B = 7` harmonic across `D ∈ {2, 4, 8, 16}`. -/
def b7HarmonicPackSet : ℕ → List ℕ
  | 2 => [35, 283, 479, 866, 1619, 1822, 2308]
  | 4 => [35, 479, 866, 3077, 3644]
  | 8 => [35, 479, 2308]
  | _ => [35, 479]

/-- **Kernel Certificate for `B = 7` Harmonic `Collatz.T₁` Evolution (`t = 35`) & Exact `(K_D, M_D)`
across `D ∈ {2, 4, 8, 16}` (`W1826` §5 lines 316–335, 355–357)**:
certifies by `decide +kernel` that:
1. evolving the `86` initial harmonic starts `[43, 128]` with weights `⌊128^2 / x⌋` for `35` steps
   of `Collatz.T₁` produces `b7HarmonicHist35` (`17` occupied sites, total mass `18,094`), and
2. `(K_D, M_D) = (2008, 1086), (1389, 792), (927, 747), (747, 600)` at `D = 2, 4, 8, 16`,
   satisfying `0 ≤ M_D ≤ K_D` and strict horizon monotonicity in `D`. -/
theorem b7_harmonic_certificate :
    evolveHist Collatz.T₁ 35 b7HarmonicInit = b7HarmonicHist35 ∧
    b7HarmonicHist35.length = 17 ∧
    histTotal b7HarmonicHist35 = 18094 ∧
    (let verts : List ℕ := b7HarmonicHist35.map Prod.fst
     let w : ℕ → ℕ := histWeight b7HarmonicHist35
     ([2, 4, 8, 16].map (fun D =>
       (packingSolver D Collatz.T₁ w verts,
        intUnmatched w verts (b7HarmonicFlow D)))) =
      [(2008, 1086), (1389, 792), (927, 747), (747, 600)] ∧
     ([2, 4, 8, 16].all (fun D =>
       checkIntFlowBool D Collatz.T₁ w verts (b7HarmonicFlow D) &&
       decide (intDefect D Collatz.T₁ w verts (b7HarmonicCut D) =
         (intUnmatched w verts (b7HarmonicFlow D) : ℤ)))) = true) := by
  decide +kernel

/-- **Exact Real-Valued `(maxPacking, maxDefect)` Theorem for `B = 7` Harmonic (`t = 35`)**:
combines `b7_harmonic_certificate` with `maxPacking_eq_of_solver_and_witness` and
`maxDefect_eq_of_flow_and_witness` to prove the exact real `(K_D, M_D)` values
`(2008, 1086)`, `(1389, 792)`, `(927, 747)`, `(747, 600)` at `D = 2, 4, 8, 16`. -/
theorem b7_harmonic_exact_maxPacking_and_maxDefect :
    let Ω : Finset ℕ := (b7HarmonicHist35.map Prod.fst).toFinset
    let p : ℕ → ℝ := fun x => (histWeight b7HarmonicHist35 x : ℝ)
    (maxPacking 2 Collatz.T₁ p Ω = 2008 ∧ maxDefect 2 Collatz.T₁ p Ω = 1086) ∧
    (maxPacking 4 Collatz.T₁ p Ω = 1389 ∧ maxDefect 4 Collatz.T₁ p Ω = 792) ∧
    (maxPacking 8 Collatz.T₁ p Ω = 927 ∧ maxDefect 8 Collatz.T₁ p Ω = 747) ∧
    (maxPacking 16 Collatz.T₁ p Ω = 747 ∧ maxDefect 16 Collatz.T₁ p Ω = 600) := by
  have hnd : (b7HarmonicHist35.map Prod.fst).Nodup := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨maxPacking_eq_of_solver_and_witness 2 Collatz.T₁ (histWeight b7HarmonicHist35)
      (b7HarmonicHist35.map Prod.fst) hnd (b7HarmonicPackSet 2).toFinset 2008
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      (maxDefect_eq_of_flow_and_witness 2 Collatz.T₁ (histWeight b7HarmonicHist35)
        (b7HarmonicHist35.map Prod.fst) hnd (b7HarmonicCut 2) (by decide) (by decide)
        (b7HarmonicFlow 2) 1086
        (by decide +kernel) (by decide +kernel) (by decide +kernel)).1⟩
  · refine ⟨maxPacking_eq_of_solver_and_witness 4 Collatz.T₁ (histWeight b7HarmonicHist35)
      (b7HarmonicHist35.map Prod.fst) hnd (b7HarmonicPackSet 4).toFinset 1389
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      (maxDefect_eq_of_flow_and_witness 4 Collatz.T₁ (histWeight b7HarmonicHist35)
        (b7HarmonicHist35.map Prod.fst) hnd (b7HarmonicCut 4) (by decide) (by decide)
        (b7HarmonicFlow 4) 792
        (by decide +kernel) (by decide +kernel) (by decide +kernel)).1⟩
  · refine ⟨maxPacking_eq_of_solver_and_witness 8 Collatz.T₁ (histWeight b7HarmonicHist35)
      (b7HarmonicHist35.map Prod.fst) hnd (b7HarmonicPackSet 8).toFinset 927
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      (maxDefect_eq_of_flow_and_witness 8 Collatz.T₁ (histWeight b7HarmonicHist35)
        (b7HarmonicHist35.map Prod.fst) hnd (b7HarmonicCut 8) (by decide) (by decide)
        (b7HarmonicFlow 8) 747
        (by decide +kernel) (by decide +kernel) (by decide +kernel)).1⟩
  · refine ⟨maxPacking_eq_of_solver_and_witness 16 Collatz.T₁ (histWeight b7HarmonicHist35)
      (b7HarmonicHist35.map Prod.fst) hnd (b7HarmonicPackSet 16).toFinset 747
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      (maxDefect_eq_of_flow_and_witness 16 Collatz.T₁ (histWeight b7HarmonicHist35)
        (b7HarmonicHist35.map Prod.fst) hnd (b7HarmonicCut 16) (by decide) (by decide)
        (b7HarmonicFlow 16) 600
        (by decide +kernel) (by decide +kernel) (by decide +kernel)).1⟩

end Collatz.NoReturnPacking
