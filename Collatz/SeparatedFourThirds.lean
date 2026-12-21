import Collatz.Cycles
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ENat.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Signed Sibling Differences at Two Separated Heights (`W1872` / `N4573`)

This module formalizes the deterministic clock algebra, Fejér kernel `L²` decomposition,
`(4 / 3)^p` endpoint discretization bounds, adversarial lag-deletion and double-Markov
estimates, and pairwise-independent Walsh-sign cancellation of Solver 8's note **`W1872`**
(*"Signed sibling differences at two separated heights"*, TK506 on `N4573`).

## Main Results

1. **§1 Exact Two-Date Sibling Clock Identity & Early-Merger Vanishing**:
   - Abstract arrival-clock framework (`IsShortcutClock`, `IsShortcutClockNat`) and
     concrete instantiation `tau12 : ℕ → ℕ∞` for the first hit of `{1, 2}` under `Collatz.T₁`.
   - Window scores `scoreH` (`h`) and `scoreG` (`g`) on `[w, v]` (`L₀ = v - w + 1`), closed-form
     agreement with `min(L₀, max(0, τ(x) - w)) / L₀`, permanent score `permInd` (`f_∞`), and
     `|h(x) - g(x)| ≤ 1 / L₀`.
   - Exact sibling-parent identity for all `z ≥ 2`:
     `siblingDiff τ w v z = scoreG τ w v (2 * z + 1) - scoreG τ w v (2 * z)`
     `= scoreH τ w v (3 * z + 2) - scoreH τ w v z`.
   - Sign uniformity across all deadlines `t ∈ [w, v]`:
     `|D(z)| = L₀⁻¹ * ∑_{t ∈ Icc w v} |1_{τ(2z+1) > t+1} - 1_{τ(2z) > t+1}|`.
   - Halving lower bounds (`x ≤ 2^s * T₁^[s] x`, `2^(t+1) < z`, and the exact `test_dates`
     bit-length threshold `2^(t+1) ≤ z`) and early-merger vanishing (`τ(z) = τ(3z+2)` and
     `D(z) = 0`, illustrated uniformly on the residue class `z = 8q + 6`).

2. **§4 Shifted-Average Fejér Kernel `L²` Identity & `(4 / 3)^p` Endpoint Discretization Bound**:
   - Exact Fejér / triangle-kernel `L²` expansion (`W1872` Eq. (5)) proved in **both** discrete
     finite-sum form (pointwise and over any finite additive group) and Lebesgue Bochner
     integral form on `ℝ` (`MeasureTheory.Integrable`), in both `1 / N²` and divided `1 / N`
     normalizations.
   - Exact rational intervals of constancy `[max(scale * z, u), min(scale * (z + 1), u + 1)]`
     for `u ∈ Ico ⌊scale * z⌋ ⌈scale * (z + 1)⌉`: strict positivity `l_u < r_u`, area conservation
     `∑_u (r_u - l_u) = scale`, endpoint discretization error `≤ 2 / scale` for `1 ≤ scale`
     (instantiated to `scale = (4 / 3)^p`), and the §3 half-unit odd-indicator bound `≤ 1`.

3. **§4 Adversarial `2 ρ N + 2` Lag-Deletion Bound, Self-Bounding Absorption, & §5 Double-Markov**:
   - Antitone subset maximization and reciprocal square-root telescoping:
     `∑_{p ∈ Del} x p ≤ ∑_{p ∈ range K} c₀ / √(1 + p) ≤ 2 * c₀ * √K` for `#Del ≤ K`.
   - Uniform adversarial lag-deletion bound when `Del_z ⊆ range N` (`#Del_z ≤ K`) depends
     arbitrarily on `z` and all observed signs, together with the §4 linear self-bounding
     absorption theorem (`Eq. (1)`).
   - Quantitative two-stage reverse-Markov / double-Markov positive-fraction theorem (`§5`)
     without assuming non-negativity of the signed quantities `X_{z, p}`.

4. **§5 Pairwise-Independent Walsh-Sign Control Cancellation & `decide +kernel` Certificate**:
   - Exact cancellation `∑_{mask < 2^k} (-1)^{popcount((z ^^^ u) &&& mask)} = 0` for all
     `(z ^^^ u) % 2^k ≠ 0` (hence all distinct `z ≠ u` in `range (2^k)`), strict separation
     `z < u` for `u ≥ ⌈(4 / 3)^p * z⌉` (`p ≥ 1, z ≥ 1`, and `p ≥ 2, z ≥ 16`), exact zero mean
     of the Walsh-signed sum versus `C_abs` for aligned signs, and an executable `decide +kernel`
     verification of concrete `W1872` clock, early-merger, and 128-mask Walsh sign-control cases.
-/

namespace Collatz
namespace SeparatedFourThirds

open Finset MeasureTheory

/-! ## Section 1: Exact Two-Date Sibling Clock Identity & Early-Merger Vanishing -/

/-- Exact even shortcut step `T₁ (2 * z) = z`. -/
theorem T₁_two_mul (z : ℕ) : T₁ (2 * z) = z := by
  have he : (2 * z) % 2 = 0 := by omega
  simp [T₁, he]

/-- Exact odd shortcut step `T₁ (2 * z + 1) = 3 * z + 2`. -/
theorem T₁_two_mul_add_one (z : ℕ) : T₁ (2 * z + 1) = 3 * z + 2 := by
  have ho : (2 * z + 1) % 2 = 1 := by omega
  simp [T₁, ho]
  omega

/-- Every shortcut step halves at most by a factor of `2`: `x ≤ 2 * T₁ x`. -/
theorem le_two_mul_T₁ (x : ℕ) : x ≤ 2 * T₁ x := by
  unfold T₁
  split_ifs <;> omega

/-- After `s` shortcut steps, `x ≤ 2 ^ s * T₁^[s] x`. -/
theorem le_two_pow_mul_iterate_T₁ (x s : ℕ) : x ≤ 2 ^ s * T₁^[s] x := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, pow_succ']
    calc
      x ≤ 2 * T₁ x := le_two_mul_T₁ x
      _ ≤ 2 * (2 ^ s * T₁^[s] (T₁ x)) := Nat.mul_le_mul_left 2 (ih (T₁ x))
      _ = 2 * 2 ^ s * T₁^[s] (T₁ x) := by ring

/-- Abstract `ℕ∞`-valued arrival clock obeying the shortcut sibling recurrence for `z ≥ 2`. -/
def IsShortcutClock (τ : ℕ → ℕ∞) : Prop :=
  ∀ z : ℕ, 2 ≤ z → τ (2 * z) = 1 + τ z ∧ τ (2 * z + 1) = 1 + τ (3 * z + 2)

/-- Abstract `ℕ`-valued arrival clock obeying the shortcut sibling recurrence for `z ≥ 2`. -/
def IsShortcutClockNat (τ₀ : ℕ → ℕ) : Prop :=
  ∀ z : ℕ, 2 ≤ z → τ₀ (2 * z) = 1 + τ₀ z ∧ τ₀ (2 * z + 1) = 1 + τ₀ (3 * z + 2)

/-- Coercing an `ℕ`-valued shortcut clock into `ℕ∞` yields an `IsShortcutClock`. -/
theorem IsShortcutClockNat.toENat {τ₀ : ℕ → ℕ} (hτ : IsShortcutClockNat τ₀) :
    IsShortcutClock (fun x => (τ₀ x : ℕ∞)) := by
  intro z hz
  obtain ⟨he, ho⟩ := hτ z hz
  dsimp only
  constructor
  · exact_mod_cast he
  · exact_mod_cast ho

/-- Predicate that the `T₁`-orbit of `x` hits the target set `{1, 2}`. -/
def HitsOneOrTwo (x : ℕ) : Prop :=
  ∃ k : ℕ, T₁^[k] x = 1 ∨ T₁^[k] x = 2

/-- For `0 < x`, `T₁^[k] x ∈ {1, 2}` is equivalent to `T₁^[k] x ≤ 2`. -/
theorem iterate_T₁_mem_one_two_iff_le_two {x : ℕ} (hx : 0 < x) (k : ℕ) :
    (T₁^[k] x = 1 ∨ T₁^[k] x = 2) ↔ T₁^[k] x ≤ 2 := by
  have hpos : 0 < T₁^[k] x := Cycles.iterate_T₁_pos hx k
  omega

/-- First-hit / arrival time of `x` into `{1, 2}` under the shortcut map `Collatz.T₁`,
valued in `ℕ∞` (`⊤` if `x` never hits `{1, 2}`). -/
noncomputable def tau12 (x : ℕ) : ℕ∞ :=
  open Classical in
  if h : ∃ k : ℕ, T₁^[k] x = 1 ∨ T₁^[k] x = 2 then (Nat.find h : ℕ∞) else ⊤

/-- `0` never hits `{1, 2}` under `T₁` (`T₁^[k] 0 = 0`). -/
theorem iterate_T₁_zero (k : ℕ) : T₁^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

theorem tau12_zero : tau12 0 = ⊤ := by
  classical
  unfold tau12
  rw [dif_neg]
  rintro ⟨k, hk⟩
  rw [iterate_T₁_zero] at hk
  omega

theorem tau12_eq_zero_of_mem {x : ℕ} (hx : x = 1 ∨ x = 2) : tau12 x = 0 := by
  classical
  unfold tau12
  have hex : ∃ k : ℕ, T₁^[k] x = 1 ∨ T₁^[k] x = 2 := ⟨0, hx⟩
  rw [dif_pos hex]
  have h0 : Nat.find hex = 0 := Nat.le_zero.mp (Nat.find_min' hex hx)
  simp [h0]

@[simp] theorem tau12_one : tau12 1 = 0 := tau12_eq_zero_of_mem (Or.inl rfl)

@[simp] theorem tau12_two : tau12 2 = 0 := tau12_eq_zero_of_mem (Or.inr rfl)

/-- For `2 < x`, hitting `{1, 2}` from `x` is equivalent to hitting `{1, 2}` from `T₁ x`. -/
theorem hitsOneOrTwo_iff_step {x : ℕ} (hx : 2 < x) :
    (∃ k : ℕ, T₁^[k] x = 1 ∨ T₁^[k] x = 2) ↔
      (∃ k : ℕ, T₁^[k] (T₁ x) = 1 ∨ T₁^[k] (T₁ x) = 2) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [Function.iterate_zero_apply] at hk
      omega
    | succ k =>
      exact ⟨k, by simpa [Function.iterate_succ_apply] using hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩

/-- One-step Bellman / arrival equation for `tau12` on `x > 2`:
`tau12 x = 1 + tau12 (T₁ x)`. -/
theorem tau12_step_of_gt_two {x : ℕ} (hx : 2 < x) :
    tau12 x = 1 + tau12 (T₁ x) := by
  classical
  unfold tau12
  by_cases h : ∃ k : ℕ, T₁^[k] x = 1 ∨ T₁^[k] x = 2
  · have h' : ∃ k : ℕ, T₁^[k] (T₁ x) = 1 ∨ T₁^[k] (T₁ x) = 2 :=
      (hitsOneOrTwo_iff_step hx).mp h
    rw [dif_pos h, dif_pos h']
    have hfind : Nat.find h = 1 + Nat.find h' := by
      apply le_antisymm
      · apply Nat.find_min' h
        have hs := Nat.find_spec h'
        simpa [Nat.add_comm 1, Function.iterate_succ_apply] using hs
      · have hs := Nat.find_spec h
        cases hfk : Nat.find h with
        | zero =>
          rw [hfk, Function.iterate_zero_apply] at hs
          omega
        | succ m =>
          rw [hfk, Function.iterate_succ_apply] at hs
          have hm : Nat.find h' ≤ m := Nat.find_min' h' hs
          omega
    exact_mod_cast hfind
  · have h' : ¬ ∃ k : ℕ, T₁^[k] (T₁ x) = 1 ∨ T₁^[k] (T₁ x) = 2 :=
      fun hc => h ((hitsOneOrTwo_iff_step hx).mpr hc)
    rw [dif_neg h, dif_neg h']
    rfl

/-- Concrete even-child arrival identity `tau12 (2 * z) = 1 + tau12 z` for `z ≥ 2`. -/
theorem tau12_two_mul {z : ℕ} (hz : 2 ≤ z) :
    tau12 (2 * z) = 1 + tau12 z := by
  have hgt : 2 < 2 * z := by omega
  rw [tau12_step_of_gt_two hgt, T₁_two_mul]

/-- Concrete odd-child arrival identity `tau12 (2 * z + 1) = 1 + tau12 (3 * z + 2)` for `z ≥ 2`. -/
theorem tau12_two_mul_add_one {z : ℕ} (hz : 2 ≤ z) :
    tau12 (2 * z + 1) = 1 + tau12 (3 * z + 2) := by
  have hgt : 2 < 2 * z + 1 := by omega
  rw [tau12_step_of_gt_two hgt, T₁_two_mul_add_one]

/-- `tau12` satisfies `IsShortcutClock`. -/
theorem isShortcutClock_tau12 : IsShortcutClock tau12 :=
  fun _ hz => ⟨tau12_two_mul hz, tau12_two_mul_add_one hz⟩

/-- For `0 < x`, `(t : ℕ∞) < tau12 x` holds iff the orbit stays strictly above `2`
at all steps `0 ≤ s ≤ t`. -/
theorem lt_tau12_iff {x t : ℕ} (hx : 0 < x) :
    (t : ℕ∞) < tau12 x ↔ ∀ s ≤ t, 2 < T₁^[s] x := by
  classical
  unfold tau12
  by_cases h : ∃ k : ℕ, T₁^[k] x = 1 ∨ T₁^[k] x = 2
  · rw [dif_pos h, Nat.cast_lt]
    constructor
    · intro hlt s hs
      have hmin := Nat.find_min h (Nat.lt_of_le_of_lt hs hlt)
      rw [iterate_T₁_mem_one_two_iff_le_two hx s] at hmin
      omega
    · intro hall
      by_contra hge
      have hle : Nat.find h ≤ t := Nat.not_lt.mp hge
      have hgt : 2 < T₁^[Nat.find h] x := hall (Nat.find h) hle
      have hspec := (iterate_T₁_mem_one_two_iff_le_two hx (Nat.find h)).mp (Nat.find_spec h)
      omega
  · rw [dif_neg h]
    simp only [ENat.natCast_lt_top, true_iff]
    intro s _
    have hnot : ¬ (T₁^[s] x = 1 ∨ T₁^[s] x = 2) := fun hs_hit => h ⟨s, hs_hit⟩
    rw [iterate_T₁_mem_one_two_iff_le_two hx s] at hnot
    omega

/-- Multi-step arrival equation before hitting `{1, 2}`:
if `2 < T₁^[s] x` for all `s < t`, then `tau12 x = t + tau12 (T₁^[t] x)`. -/
theorem tau12_eq_add_iterate {x t : ℕ} (hno : ∀ s < t, 2 < T₁^[s] x) :
    tau12 x = (t : ℕ∞) + tau12 (T₁^[t] x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ih' : tau12 x = (t : ℕ∞) + tau12 (T₁^[t] x) :=
      ih (fun s hs => hno s (Nat.lt_succ_of_lt hs))
    have hgt : 2 < T₁^[t] x := hno t (Nat.lt_succ_self t)
    rw [ih', tau12_step_of_gt_two hgt, Function.iterate_succ_apply', ← add_assoc]
    have hcast : (t : ℕ∞) + 1 = ((t + 1 : ℕ) : ℕ∞) := rfl
    rw [hcast]

/-- Late-arrival indicator `f_t(x) = 1_{τ(x) > t}` (`W1872` §1 line 9). -/
noncomputable def lateInd (τ : ℕ → ℕ∞) (t x : ℕ) : ℝ :=
  open Classical in
  if (t : ℕ∞) < τ x then 1 else 0

/-- Window length `L₀ = v - w + 1` (`W1872` §1 line 9). -/
def windowLen (w v : ℕ) : ℕ := v - w + 1

/-- Parent window score `h(x) = L₀⁻¹ * ∑_{t ∈ Icc w v} 1_{τ(x) > t}` (`W1872` §1 line 12). -/
noncomputable def scoreH (τ : ℕ → ℕ∞) (w v x : ℕ) : ℝ :=
  ((windowLen w v : ℝ))⁻¹ * ∑ t ∈ Finset.Icc w v, lateInd τ t x

/-- Child window score `g(x) = L₀⁻¹ * ∑_{t ∈ Icc w v} 1_{τ(x) > t + 1}` (`W1872` §1 line 12). -/
noncomputable def scoreG (τ : ℕ → ℕ∞) (w v x : ℕ) : ℝ :=
  ((windowLen w v : ℝ))⁻¹ * ∑ t ∈ Finset.Icc w v, lateInd τ (t + 1) x

/-- Signed sibling difference `D(z) = g(2z + 1) - g(2z)` (`W1872` §1 line 13). -/
noncomputable def siblingDiff (τ : ℕ → ℕ∞) (w v z : ℕ) : ℝ :=
  scoreG τ w v (2 * z + 1) - scoreG τ w v (2 * z)

/-- `ℕ`-valued clock specializations of `lateInd`, `scoreH`, `scoreG`, and `siblingDiff`. -/
def lateIndNat (τ₀ : ℕ → ℕ) (t x : ℕ) : ℝ :=
  if t < τ₀ x then 1 else 0

noncomputable def scoreHNat (τ₀ : ℕ → ℕ) (w v x : ℕ) : ℝ :=
  ((windowLen w v : ℝ))⁻¹ * ∑ t ∈ Finset.Icc w v, lateIndNat τ₀ t x

noncomputable def scoreGNat (τ₀ : ℕ → ℕ) (w v x : ℕ) : ℝ :=
  ((windowLen w v : ℝ))⁻¹ * ∑ t ∈ Finset.Icc w v, lateIndNat τ₀ (t + 1) x

noncomputable def siblingDiffNat (τ₀ : ℕ → ℕ) (w v z : ℕ) : ℝ :=
  scoreGNat τ₀ w v (2 * z + 1) - scoreGNat τ₀ w v (2 * z)

/-- Permanent escape indicator `f_∞(x) = 1_{τ(x) = ⊤}` (`W1872` §1 line 51). -/
noncomputable def permInd (τ : ℕ → ℕ∞) (x : ℕ) : ℝ :=
  open Classical in
  if τ x = ⊤ then 1 else 0

theorem lateInd_coe_eq (τ₀ : ℕ → ℕ) (t x : ℕ) :
    lateInd (fun y => (τ₀ y : ℕ∞)) t x = lateIndNat τ₀ t x := by
  classical
  unfold lateInd lateIndNat
  simp only [Nat.cast_lt]

theorem scoreH_coe_eq (τ₀ : ℕ → ℕ) (w v x : ℕ) :
    scoreH (fun y => (τ₀ y : ℕ∞)) w v x = scoreHNat τ₀ w v x := by
  simp only [scoreH, scoreHNat, lateInd_coe_eq]

theorem scoreG_coe_eq (τ₀ : ℕ → ℕ) (w v x : ℕ) :
    scoreG (fun y => (τ₀ y : ℕ∞)) w v x = scoreGNat τ₀ w v x := by
  simp only [scoreG, scoreGNat, lateInd_coe_eq]

theorem siblingDiff_coe_eq (τ₀ : ℕ → ℕ) (w v z : ℕ) :
    siblingDiff (fun y => (τ₀ y : ℕ∞)) w v z = siblingDiffNat τ₀ w v z := by
  simp only [siblingDiff, siblingDiffNat, scoreG_coe_eq]

/-- `scoreG τ w v x` coincides with `scoreH τ (w + 1) (v + 1) x` when `w ≤ v`,
matching `siblings(z, w, v) = score(2*z+1, w+1, v+1) - score(2*z, w+1, v+1)` in
`check_separated_siblings.py` (lines 173–179). -/
theorem scoreG_eq_scoreH_shift (τ : ℕ → ℕ∞) {w v : ℕ} (_hwv : w ≤ v) (x : ℕ) :
    scoreG τ w v x = scoreH τ (w + 1) (v + 1) x := by
  unfold scoreG scoreH windowLen
  have hlen : (v + 1) - (w + 1) + 1 = v - w + 1 := by omega
  rw [hlen]
  congr 1
  refine Finset.sum_bij (fun t _ => t + 1) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_Icc] at ht ⊢
    omega
  · intro t₁ _ t₂ _ heq
    omega
  · intro t' ht'
    rw [Finset.mem_Icc] at ht'
    exact ⟨t' - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

/-- Closed-form identity for `scoreHNat` (`score(x, w, v)` in `check_separated_siblings.py`
line 174): for `w ≤ v`, `∑_{t ∈ Icc w v} 1_{τ₀(x) > t} = min (v - w + 1) (τ₀ x - w)`. -/
theorem sum_lateIndNat_eq_min (τ₀ : ℕ → ℕ) {w v : ℕ} (hwv : w ≤ v) (x : ℕ) :
    ∑ t ∈ Finset.Icc w v, lateIndNat τ₀ t x =
      ((min (v - w + 1) (τ₀ x - w) : ℕ) : ℝ) := by
  unfold lateIndNat
  rw [← Finset.sum_filter]
  have hfilt :
      (Finset.Icc w v).filter (fun t => t < τ₀ x) =
        Finset.Ico w (min (v + 1) (max w (τ₀ x))) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
  congr 1
  omega

theorem scoreHNat_eq_closed_form (τ₀ : ℕ → ℕ) {w v : ℕ} (hwv : w ≤ v) (x : ℕ) :
    scoreHNat τ₀ w v x =
      ((min (v - w + 1) (τ₀ x - w) : ℕ) : ℝ) / ((v - w + 1 : ℕ) : ℝ) := by
  unfold scoreHNat windowLen
  rw [sum_lateIndNat_eq_min τ₀ hwv x, inv_mul_eq_div]

/-- Exact `ℕ∞` deadline shift equivalence: `(t + 1 : ℕ∞) < 1 + a ↔ (t : ℕ∞) < a`,
valid uniformly for both finite arrival times and `a = ⊤`. -/
theorem natCast_succ_lt_one_add_iff (t : ℕ) (a : ℕ∞) :
    ((t + 1 : ℕ) : ℕ∞) < 1 + a ↔ (t : ℕ∞) < a := by
  cases a with
  | top =>
    simp
  | coe m =>
    have h1 : (1 : ℕ∞) + (m : ℕ∞) = ((1 + m : ℕ) : ℕ∞) := rfl
    rw [h1, Nat.cast_lt, Nat.cast_lt]
    omega

theorem lateInd_succ_of_eq_one_add (τ : ℕ → ℕ∞) {y u : ℕ} (h : τ y = 1 + τ u) (t : ℕ) :
    lateInd τ (t + 1) y = lateInd τ t u := by
  classical
  unfold lateInd
  rw [h]
  by_cases hlt : (t : ℕ∞) < τ u
  · have hlt' : ((t + 1 : ℕ) : ℕ∞) < 1 + τ u :=
      (natCast_succ_lt_one_add_iff t (τ u)).mpr hlt
    rw [if_pos hlt', if_pos hlt]
  · have hlt' : ¬ ((t + 1 : ℕ) : ℕ∞) < 1 + τ u :=
      fun hc => hlt ((natCast_succ_lt_one_add_iff t (τ u)).mp hc)
    rw [if_neg hlt', if_neg hlt]

/-- Even child score identity: `g(2z) = h(z)` for all `z ≥ 2` under `IsShortcutClock τ`. -/
theorem scoreG_two_mul_eq_scoreH {τ : ℕ → ℕ∞} (hτ : IsShortcutClock τ)
    (w v : ℕ) {z : ℕ} (hz : 2 ≤ z) :
    scoreG τ w v (2 * z) = scoreH τ w v z := by
  unfold scoreG scoreH
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  exact lateInd_succ_of_eq_one_add τ (hτ z hz).1 t

/-- Odd child score identity: `g(2z + 1) = h(3z + 2)` for all `z ≥ 2` under `IsShortcutClock τ`. -/
theorem scoreG_two_mul_add_one_eq_scoreH {τ : ℕ → ℕ∞} (hτ : IsShortcutClock τ)
    (w v : ℕ) {z : ℕ} (hz : 2 ≤ z) :
    scoreG τ w v (2 * z + 1) = scoreH τ w v (3 * z + 2) := by
  unfold scoreG scoreH
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  exact lateInd_succ_of_eq_one_add τ (hτ z hz).2 t

/-- **Exact Two-Date Sibling-Parent Identity (`W1872` §1 line 13, abstract `ℕ∞` clock)**:
For any shortcut arrival clock `τ` and all `z ≥ 2`,
`D(z) := g(2z + 1) - g(2z) = h(3z + 2) - h(z)`. -/
theorem siblingDiff_eq_parentDiff {τ : ℕ → ℕ∞} (hτ : IsShortcutClock τ)
    (w v : ℕ) {z : ℕ} (hz : 2 ≤ z) :
    siblingDiff τ w v z = scoreH τ w v (3 * z + 2) - scoreH τ w v z := by
  unfold siblingDiff
  rw [scoreG_two_mul_add_one_eq_scoreH hτ w v hz, scoreG_two_mul_eq_scoreH hτ w v hz]

/-- **Exact Two-Date Sibling-Parent Identity (`W1872` §1 line 13, abstract `ℕ` clock)**. -/
theorem siblingDiffNat_eq_parentDiffNat {τ₀ : ℕ → ℕ} (hτ : IsShortcutClockNat τ₀)
    (w v : ℕ) {z : ℕ} (hz : 2 ≤ z) :
    siblingDiffNat τ₀ w v z = scoreHNat τ₀ w v (3 * z + 2) - scoreHNat τ₀ w v z := by
  rw [← siblingDiff_coe_eq, ← scoreH_coe_eq, ← scoreH_coe_eq]
  exact siblingDiff_eq_parentDiff hτ.toENat w v hz

/-- **Exact Two-Date Sibling-Parent Identity for `Collatz.T₁` (`W1872` §1 line 13)**:
For the first-hit arrival time `tau12` into `{1, 2}` and all `z ≥ 2`,
`siblingDiff tau12 w v z = scoreH tau12 w v (3 * z + 2) - scoreH tau12 w v z`. -/
theorem tau12_siblingDiff_eq_parentDiff (w v : ℕ) {z : ℕ} (hz : 2 ≤ z) :
    siblingDiff tau12 w v z = scoreH tau12 w v (3 * z + 2) - scoreH tau12 w v z :=
  siblingDiff_eq_parentDiff isShortcutClock_tau12 w v hz

/-- Permanent-label (`f_∞`) sibling-parent identity (`W1872` §1 line 51):
for `z ≥ 2`, `f_∞(2z + 1) - f_∞(2z) = f_∞(3z + 2) - f_∞(z)`. -/
theorem permInd_sibling_eq_parent {τ : ℕ → ℕ∞} (hτ : IsShortcutClock τ)
    {z : ℕ} (hz : 2 ≤ z) :
    permInd τ (2 * z + 1) - permInd τ (2 * z) =
      permInd τ (3 * z + 2) - permInd τ z := by
  classical
  have h1top : ∀ a : ℕ∞, 1 + a = ⊤ ↔ a = ⊤ := by
    intro a
    cases a with
    | top => simp
    | coe m =>
      have hc : (1 : ℕ∞) + (m : ℕ∞) = ((1 + m : ℕ) : ℕ∞) := rfl
      rw [hc]
      simp
  unfold permInd
  rw [(hτ z hz).1, (hτ z hz).2]
  simp only [h1top]

/-- One-date shift bound `|h(x) - g(x)| ≤ 1 / L₀` (`W1872` §3 line 98) for `w ≤ v`. -/
theorem abs_scoreH_sub_scoreG_le (τ : ℕ → ℕ∞) {w v : ℕ} (hwv : w ≤ v) (x : ℕ) :
    |scoreH τ w v x - scoreG τ w v x| ≤ 1 / (windowLen w v : ℝ) := by
  unfold scoreH scoreG
  rw [← mul_sub, abs_mul]
  have hLpos : 0 < (windowLen w v : ℝ) := by
    unfold windowLen
    exact_mod_cast (by omega : 0 < v - w + 1)
  rw [abs_of_pos (inv_pos.mpr hLpos), one_div]
  suffices hsum :
      |∑ t ∈ Finset.Icc w v, lateInd τ t x -
        ∑ t ∈ Finset.Icc w v, lateInd τ (t + 1) x| ≤ 1 by
    calc
      (windowLen w v : ℝ)⁻¹ *
          |∑ t ∈ Finset.Icc w v, lateInd τ t x -
            ∑ t ∈ Finset.Icc w v, lateInd τ (t + 1) x|
        ≤ (windowLen w v : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hLpos))
      _ = (windowLen w v : ℝ)⁻¹ := mul_one _
  have htel :
      (∑ t ∈ Finset.Icc w v, lateInd τ t x) -
        (∑ t ∈ Finset.Icc w v, lateInd τ (t + 1) x) =
        lateInd τ w x - lateInd τ (v + 1) x := by
    have hIco : Finset.Icc w v = Finset.Ico w (v + 1) := rfl
    rw [hIco, ← Finset.sum_sub_distrib]
    have hneg :
        ∑ t ∈ Finset.Ico w (v + 1), (lateInd τ t x - lateInd τ (t + 1) x) =
          - ∑ t ∈ Finset.Ico w (v + 1), (lateInd τ (t + 1) x - lateInd τ t x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [hneg, Finset.sum_Ico_sub (fun t => lateInd τ t x) (by omega : w ≤ v + 1)]
    ring
  rw [htel]
  classical
  have h01 : ∀ s : ℕ, 0 ≤ lateInd τ s x ∧ lateInd τ s x ≤ 1 := by
    intro s
    unfold lateInd
    split_ifs <;> constructor <;> norm_num
  rw [abs_le]
  constructor <;> linarith [(h01 w).1, (h01 w).2, (h01 (v + 1)).1, (h01 (v + 1)).2]

/-- **Sign Uniformity Across All Deadlines in `[w, v]` (`W1872` §2 line 62 & `test_dates`
lines 187–189)**:
Because the ordering between `τ(2z + 1)` and `τ(2z)` is independent of the deadline `t`,
all nonzero terms `1_{τ(2z+1) > t+1} - 1_{τ(2z) > t+1}` have the same sign, so
`|D(z)| = L₀⁻¹ * ∑_{t ∈ Icc w v} |1_{τ(2z+1) > t+1} - 1_{τ(2z) > t+1}|`. -/
theorem abs_siblingDiff_eq_sum_abs (τ : ℕ → ℕ∞) (w v z : ℕ) :
    |siblingDiff τ w v z| =
      ((windowLen w v : ℝ))⁻¹ *
        ∑ t ∈ Finset.Icc w v,
          |lateInd τ (t + 1) (2 * z + 1) - lateInd τ (t + 1) (2 * z)| := by
  classical
  unfold siblingDiff scoreG
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  have hL_nonneg : 0 ≤ ((windowLen w v : ℝ))⁻¹ := by
    unfold windowLen
    positivity
  rw [abs_of_nonneg hL_nonneg]
  congr 1
  rcases le_total (τ (2 * z)) (τ (2 * z + 1)) with hle | hle
  · have hterm_nonneg :
        ∀ t : ℕ, 0 ≤ lateInd τ (t + 1) (2 * z + 1) - lateInd τ (t + 1) (2 * z) := by
      intro t
      unfold lateInd
      by_cases h1 : ((t + 1 : ℕ) : ℕ∞) < τ (2 * z)
      · have h2 : ((t + 1 : ℕ) : ℕ∞) < τ (2 * z + 1) := lt_of_lt_of_le h1 hle
        rw [if_pos h2, if_pos h1]
        norm_num
      · rw [if_neg h1]
        split_ifs <;> norm_num
    rw [abs_of_nonneg (Finset.sum_nonneg fun t _ => hterm_nonneg t)]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (abs_of_nonneg (hterm_nonneg t)).symm
  · have hterm_nonpos :
        ∀ t : ℕ, lateInd τ (t + 1) (2 * z + 1) - lateInd τ (t + 1) (2 * z) ≤ 0 := by
      intro t
      unfold lateInd
      by_cases h1 : ((t + 1 : ℕ) : ℕ∞) < τ (2 * z + 1)
      · have h2 : ((t + 1 : ℕ) : ℕ∞) < τ (2 * z) := lt_of_lt_of_le h1 hle
        rw [if_pos h1, if_pos h2]
        norm_num
      · rw [if_neg h1]
        split_ifs <;> norm_num
    rw [abs_of_nonpos (Finset.sum_nonpos fun t _ => hterm_nonpos t), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (abs_of_nonpos (hterm_nonpos t)).symm

/-- Sign uniformity specialized to `Collatz.T₁`'s arrival clock `tau12`. -/
theorem abs_tau12_siblingDiff_eq_sum_abs (w v z : ℕ) :
    |siblingDiff tau12 w v z| =
      ((windowLen w v : ℝ))⁻¹ *
        ∑ t ∈ Finset.Icc w v,
          |lateInd tau12 (t + 1) (2 * z + 1) - lateInd tau12 (t + 1) (2 * z)| :=
  abs_siblingDiff_eq_sum_abs tau12 w v z

/-- Sign uniformity for any `ℕ`-valued arrival clock `τ₀`. -/
theorem abs_siblingDiffNat_eq_sum_abs (τ₀ : ℕ → ℕ) (w v z : ℕ) :
    |siblingDiffNat τ₀ w v z| =
      ((windowLen w v : ℝ))⁻¹ *
        ∑ t ∈ Finset.Icc w v,
          |lateIndNat τ₀ (t + 1) (2 * z + 1) - lateIndNat τ₀ (t + 1) (2 * z)| := by
  rw [← siblingDiff_coe_eq, abs_siblingDiff_eq_sum_abs]
  simp only [lateInd_coe_eq]

/-- If `2 ^ (t + 1) < z` (in particular if `2 ^ (t + 2) ≤ z`), neither `z` nor `3 * z + 2`
can reach `{1, 2}` within `t` steps: `∀ s ≤ t, 2 < T₁^[s] z ∧ 2 < T₁^[s] (3 * z + 2)`. -/
theorem gt_two_iterate_of_two_pow_lt {z t : ℕ} (hz : 2 ^ (t + 1) < z) :
    ∀ s ≤ t, 2 < T₁^[s] z ∧ 2 < T₁^[s] (3 * z + 2) := by
  intro s hs
  have hpow : 2 ^ s ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hs
  have h2t : 2 ^ (t + 1) = 2 ^ t * 2 := by rw [pow_succ]
  have hz_bound : 2 ^ s * 2 < 2 ^ s * T₁^[s] z := by
    calc
      2 ^ s * 2 ≤ 2 ^ t * 2 := Nat.mul_le_mul_right 2 hpow
      _ = 2 ^ (t + 1) := h2t.symm
      _ < z := hz
      _ ≤ 2 ^ s * T₁^[s] z := le_two_pow_mul_iterate_T₁ z s
  have h3z_bound : 2 ^ s * 2 < 2 ^ s * T₁^[s] (3 * z + 2) := by
    calc
      2 ^ s * 2 < z := by
        calc
          2 ^ s * 2 ≤ 2 ^ t * 2 := Nat.mul_le_mul_right 2 hpow
          _ = 2 ^ (t + 1) := h2t.symm
          _ < z := hz
      _ < 3 * z + 2 := by omega
      _ ≤ 2 ^ s * T₁^[s] (3 * z + 2) := le_two_pow_mul_iterate_T₁ (3 * z + 2) s
  have hs_pos : 0 < 2 ^ s := Nat.two_pow_pos s
  exact ⟨Nat.lt_of_mul_lt_mul_left hz_bound, Nat.lt_of_mul_lt_mul_left h3z_bound⟩

/-- Under the exact bit-length threshold `2 ^ (t + 1) ≤ z` (`t ≤ z.bit_length() - 2` in
`test_dates` line 190), `2 < T₁^[s] z` holds for all `s < t`, while `2 < T₁^[s] (3 * z + 2)`
holds for all `s ≤ t` (including `s = t`!). -/
theorem gt_two_iterate_of_two_pow_le {z t : ℕ} (hz : 2 ^ (t + 1) ≤ z) :
    (∀ s < t, 2 < T₁^[s] z) ∧ (∀ s ≤ t, 2 < T₁^[s] (3 * z + 2)) := by
  constructor
  · intro s hs
    have hpow : 2 ^ (s + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hs
    have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
    have hbound : 2 ^ s * 2 < 2 ^ s * T₁^[s] z := by
      calc
        2 ^ s * 2 = 2 ^ (s + 1) := by rw [pow_succ]
        _ ≤ 2 ^ t := hpow
        _ < 2 ^ t * 2 := by omega
        _ = 2 ^ (t + 1) := by rw [pow_succ]
        _ ≤ z := hz
        _ ≤ 2 ^ s * T₁^[s] z := le_two_pow_mul_iterate_T₁ z s
    exact Nat.lt_of_mul_lt_mul_left hbound
  · intro s hs
    have hpow : 2 ^ s ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hs
    have h2s_pos : 0 < 2 ^ s := Nat.two_pow_pos s
    have hbound : 2 ^ s * 2 < 2 ^ s * T₁^[s] (3 * z + 2) := by
      calc
        2 ^ s * 2 ≤ 2 ^ t * 2 := Nat.mul_le_mul_right 2 hpow
        _ = 2 ^ (t + 1) := by rw [pow_succ]
        _ ≤ z := hz
        _ < 3 * z + 2 := by omega
        _ ≤ 2 ^ s * T₁^[s] (3 * z + 2) := le_two_pow_mul_iterate_T₁ (3 * z + 2) s
    exact Nat.lt_of_mul_lt_mul_left hbound

/-- Consequently, whenever `2 ^ (t + 1) ≤ z` AND `T₁^[t] z = T₁^[t] (3 * z + 2)` (`test_dates`
lines 190–191), **both** trajectories stay strictly above `2` at all steps `s ≤ t`
(including `s = t`). -/
theorem gt_two_iterate_le_of_two_pow_le_and_merge {z t : ℕ}
    (hz : 2 ^ (t + 1) ≤ z) (hmerge : T₁^[t] z = T₁^[t] (3 * z + 2)) :
    ∀ s ≤ t, 2 < T₁^[s] z ∧ 2 < T₁^[s] (3 * z + 2) := by
  obtain ⟨hz_lt, h3z_le⟩ := gt_two_iterate_of_two_pow_le hz
  intro s hs
  refine ⟨?_, h3z_le s hs⟩
  rcases Nat.eq_or_lt_of_le hs with rfl | hslt
  · rw [hmerge]
    exact h3z_le s le_rfl
  · exact hz_lt s hslt

/-- Equal parent arrival times `τ(z) = τ(3z + 2)` force `D(z) = 0` for `z ≥ 2`. -/
theorem siblingDiff_eq_zero_of_tau_eq {τ : ℕ → ℕ∞} (hτ : IsShortcutClock τ)
    (w v : ℕ) {z : ℕ} (hz : 2 ≤ z) (heq : τ z = τ (3 * z + 2)) :
    siblingDiff τ w v z = 0 := by
  rw [siblingDiff_eq_parentDiff hτ w v hz]
  unfold scoreH lateInd
  simp only [heq, sub_self]

/-- **Early-Merger Vanishing (`W1872` §1 line 16, trajectory form)**:
If `T₁^[t] z = T₁^[t] (3 * z + 2)` before either `z` or `3 * z + 2` hits `{1, 2}`
(i.e. `∀ s < t, 2 < T₁^[s] z ∧ 2 < T₁^[s] (3 * z + 2)`), then `tau12 z = tau12 (3 * z + 2)`
and (for `z ≥ 2`) `siblingDiff tau12 w v z = 0`. -/
theorem early_merger_tau12_eq_and_siblingDiff_zero {z t : ℕ} (hz : 2 ≤ z)
    (hno : ∀ s < t, 2 < T₁^[s] z ∧ 2 < T₁^[s] (3 * z + 2))
    (hmerge : T₁^[t] z = T₁^[t] (3 * z + 2)) (w v : ℕ) :
    tau12 z = tau12 (3 * z + 2) ∧ siblingDiff tau12 w v z = 0 := by
  have htau : tau12 z = tau12 (3 * z + 2) := by
    rw [tau12_eq_add_iterate (fun s hs => (hno s hs).1),
      tau12_eq_add_iterate (fun s hs => (hno s hs).2), hmerge]
  exact ⟨htau, siblingDiff_eq_zero_of_tau_eq isShortcutClock_tau12 w v hz htau⟩

/-- **Early-Merger Vanishing (`W1872` §1 line 16, clock-inequality form `t < τ(z)` and
`t < τ(3z + 2)`)**. -/
theorem early_merger_of_lt_tau12 {z t : ℕ} (hz : 2 ≤ z)
    (htz : (t : ℕ∞) < tau12 z) (ht3z : (t : ℕ∞) < tau12 (3 * z + 2))
    (hmerge : T₁^[t] z = T₁^[t] (3 * z + 2)) (w v : ℕ) :
    tau12 z = tau12 (3 * z + 2) ∧ siblingDiff tau12 w v z = 0 := by
  have h1 := (lt_tau12_iff (by omega : 0 < z)).mp htz
  have h2 := (lt_tau12_iff (by omega : 0 < 3 * z + 2)).mp ht3z
  exact early_merger_tau12_eq_and_siblingDiff_zero hz
    (fun s hs => ⟨h1 s (Nat.le_of_lt hs), h2 s (Nat.le_of_lt hs)⟩) hmerge w v

/-- **Early-Merger Vanishing under `test_dates`'s Bit-Length Condition (`2 ^ (t + 1) ≤ z`,
`W1872` lines 190–193)**:
Whenever `2 ^ (t + 1) ≤ z` and `T₁^[t] z = T₁^[t] (3 * z + 2)`, neither parent reaches
`{1, 2}` by step `t`, `tau12 z = tau12 (3 * z + 2)`, and `siblingDiff tau12 w v z = 0`. -/
theorem early_merger_of_two_pow_le {z t : ℕ} (hz : 2 ^ (t + 1) ≤ z)
    (hmerge : T₁^[t] z = T₁^[t] (3 * z + 2)) (w v : ℕ) :
    (∀ s ≤ t, 2 < T₁^[s] z ∧ 2 < T₁^[s] (3 * z + 2)) ∧
      tau12 z = tau12 (3 * z + 2) ∧
      siblingDiff tau12 w v z = 0 := by
  have hall := gt_two_iterate_le_of_two_pow_le_and_merge hz hmerge
  have hz2 : 2 ≤ z := by
    have h2 : 2 ≤ 2 ^ (t + 1) := by
      rw [pow_succ']
      have hp : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      omega
    omega
  obtain ⟨htau, hD⟩ := early_merger_tau12_eq_and_siblingDiff_zero hz2
    (fun s hs => hall s (Nat.le_of_lt hs)) hmerge w v
  exact ⟨hall, htau, hD⟩

/-- Concrete infinite affine-lifting family (`z = 8 * q + 6`, cf. `W1872` §4 line 125 / `N3330`):
for **every** `q : ℕ`, `z = 8 * q + 6` and `3 * z + 2 = 24 * q + 20` merge in `t = 2` steps at
`6 * q + 5` without visiting `{1, 2}`, forcing `tau12 (8 * q + 6) = tau12 (3 * (8 * q + 6) + 2)`
and `siblingDiff tau12 w v (8 * q + 6) = 0` on every window `[w, v]`. -/
theorem early_merger_mod8_six (q w v : ℕ) :
    T₁^[2] (8 * q + 6) = 6 * q + 5 ∧
      T₁^[2] (3 * (8 * q + 6) + 2) = 6 * q + 5 ∧
      tau12 (8 * q + 6) = tau12 (3 * (8 * q + 6) + 2) ∧
      siblingDiff tau12 w v (8 * q + 6) = 0 := by
  have hz1 : T₁ (8 * q + 6) = 4 * q + 3 := by
    have h : 8 * q + 6 = 2 * (4 * q + 3) := by ring
    rw [h, T₁_two_mul]
  have hz2 : T₁ (4 * q + 3) = 6 * q + 5 := by
    have h : 4 * q + 3 = 2 * (2 * q + 1) + 1 := by ring
    rw [h, T₁_two_mul_add_one]
    ring
  have h3z1 : T₁ (3 * (8 * q + 6) + 2) = 12 * q + 10 := by
    have h : 3 * (8 * q + 6) + 2 = 2 * (12 * q + 10) := by ring
    rw [h, T₁_two_mul]
  have h3z2 : T₁ (12 * q + 10) = 6 * q + 5 := by
    have h : 12 * q + 10 = 2 * (6 * q + 5) := by ring
    rw [h, T₁_two_mul]
  have hit_z : T₁^[2] (8 * q + 6) = 6 * q + 5 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hz1, hz2]
  have hit_3z : T₁^[2] (3 * (8 * q + 6) + 2) = 6 * q + 5 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h3z1, h3z2]
  have hno : ∀ s < 2, 2 < T₁^[s] (8 * q + 6) ∧ 2 < T₁^[s] (3 * (8 * q + 6) + 2) := by
    intro s hs
    interval_cases s
    · simp only [Function.iterate_zero_apply]
      omega
    · simp only [Function.iterate_one, hz1, h3z1]
      omega
  obtain ⟨htau, hD⟩ := early_merger_tau12_eq_and_siblingDiff_zero (by omega : 2 ≤ 8 * q + 6)
    hno (hit_z.trans hit_3z.symm) w v
  exact ⟨hit_z, hit_3z, htau, hD⟩

/-! ## Section 2: Shifted-Average Fejér Kernel `L²` Identity & `(4 / 3)^p` Endpoint Bound -/

/-- Shifted-average operator `M H y = (1 / N) * ∑_{i ∈ range N} H (y - i * β)`
(`W1872` §3 line 80 & §4 Eq. (5)). -/
noncomputable def shiftedAvg (N : ℕ) (β : ℝ) (H : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, H (y - (i : ℝ) * β)

/-- Discrete shifted-average operator on any additive commutative group `G`
(`(1 / N) * ∑_{i ∈ range N} F (x - i • b)`), modeling the discrete circle of `W1872` §3. -/
noncomputable def discreteShiftedAvg {G : Type*} [AddCommGroup G]
    (N : ℕ) (b : G) (F : G → ℝ) (x : G) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, F (x - i • b)

/-- `Finset.Ico 1 N` equals `Finset.Icc 1 (N - 1)` for every `N : ℕ` (including `N = 0, 1`). -/
theorem Ico_one_eq_Icc_one_sub_one (N : ℕ) :
    Finset.Ico 1 N = Finset.Icc 1 (N - 1) := by
  ext p
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- Exact algebraic Fejér / triangle-kernel expansion of `(∑_{i < N} a_i)^2` into diagonal
and lag-`p` off-diagonal sums (`1 ≤ p ≤ N - 1`). -/
theorem sq_sum_range_fejer (N : ℕ) (a : ℕ → ℝ) :
    (∑ i ∈ Finset.range N, a i) ^ 2 =
      (∑ i ∈ Finset.range N, (a i) ^ 2) +
        2 * ∑ p ∈ Finset.Icc 1 (N - 1),
          ∑ j ∈ Finset.range (N - p), a (j + p) * a j := by
  rw [← Ico_one_eq_Icc_one_sub_one N]
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero => simp
    | succ m =>
      set M := m + 1
      have hM_pos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le m)
      rw [Finset.sum_range_succ, add_sq, ih, Finset.sum_range_succ _ M]
      have hIco : Finset.Ico 1 (M + 1) = insert M (Finset.Ico 1 M) := by
        ext p
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotMem : M ∉ Finset.Ico 1 M := by simp
      rw [hIco, Finset.sum_insert hnotMem]
      have htop :
          ∑ j ∈ Finset.range (M + 1 - M), a (j + M) * a j = a M * a 0 := by
        have h1 : M + 1 - M = 1 := by omega
        rw [h1, Finset.sum_range_one, zero_add]
      have hrest :
          ∑ p ∈ Finset.Ico 1 M, ∑ j ∈ Finset.range (M + 1 - p), a (j + p) * a j =
            (∑ p ∈ Finset.Ico 1 M, ∑ j ∈ Finset.range (M - p), a (j + p) * a j) +
              ∑ p ∈ Finset.Ico 1 M, a M * a (M - p) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_lt : p < M := (Finset.mem_Ico.mp hp).2
        have hsub : M + 1 - p = (M - p) + 1 := by omega
        rw [hsub, Finset.sum_range_succ, Nat.sub_add_cancel (Nat.le_of_lt hp_lt)]
      have hbij :
          a M * a 0 + ∑ p ∈ Finset.Ico 1 M, a M * a (M - p) =
            ∑ j ∈ Finset.range M, a M * a j := by
        have hcomb :
            a M * a 0 + ∑ p ∈ Finset.Ico 1 M, a M * a (M - p) =
              ∑ p ∈ Finset.Ico 1 (M + 1), a M * a (M - p) := by
          rw [hIco, Finset.sum_insert hnotMem, Nat.sub_self]
        rw [hcomb]
        refine Finset.sum_bij (fun p _ => M - p) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_Ico] at hp
          rw [Finset.mem_range]
          omega
        · intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_Ico] at hp₁ hp₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨M - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _
          rfl
      rw [htop, hrest]
      have hcross :
          2 * (∑ i ∈ Finset.range M, a i) * a M =
            2 * ∑ j ∈ Finset.range M, a M * a j := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      linarith

/-- Pointwise Fejér expansion of `(shiftedAvg N β H y)^2`. -/
theorem shiftedAvg_sq_eq (N : ℕ) (β : ℝ) (H : ℝ → ℝ) (y : ℝ) :
    (shiftedAvg N β H y) ^ 2 =
      (1 / (N : ℝ) ^ 2) *
        ((∑ i ∈ Finset.range N, (H (y - (i : ℝ) * β)) ^ 2) +
          2 * ∑ p ∈ Finset.Icc 1 (N - 1),
            ∑ j ∈ Finset.range (N - p),
              H (y - ((j + p : ℕ) : ℝ) * β) * H (y - (j : ℝ) * β)) := by
  unfold shiftedAvg
  rw [mul_pow, one_div_pow, sq_sum_range_fejer]

/-- **Discrete Finite-Sum Fejér Kernel `L²` Identity (`1 / N^2` form)**:
For any finite additive commutative group `G` (such as the discrete circle `ZMod M`),
`∑ x, (discreteShiftedAvg N b F x)^2` expands into the exact Fejér triangle-kernel sum. -/
theorem discrete_fejer_L2_sum_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (N : ℕ) (b : G) (F : G → ℝ) :
    ∑ x : G, (discreteShiftedAvg N b F x) ^ 2 =
      (1 / (N : ℝ) ^ 2) *
        ((N : ℝ) * (∑ x : G, (F x) ^ 2) +
          2 * ∑ p ∈ Finset.Icc 1 (N - 1),
            ((N - p : ℕ) : ℝ) * ∑ x : G, F x * F (x + p • b)) := by
  have hpt :
      ∀ x : G,
        (discreteShiftedAvg N b F x) ^ 2 =
          (1 / (N : ℝ) ^ 2) *
            ((∑ i ∈ Finset.range N, (F (x - i • b)) ^ 2) +
              2 * ∑ p ∈ Finset.Icc 1 (N - 1),
                ∑ j ∈ Finset.range (N - p),
                  F (x - (j + p) • b) * F (x - j • b)) := by
    intro x
    unfold discreteShiftedAvg
    rw [mul_pow, one_div_pow, sq_sum_range_fejer]
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  have hdiag :
      ∑ x : G, ∑ i ∈ Finset.range N, (F (x - i • b)) ^ 2 =
        (N : ℝ) * ∑ x : G, (F x) ^ 2 := by
    rw [Finset.sum_comm]
    have hshift : ∀ i : ℕ, ∑ x : G, (F (x - i • b)) ^ 2 = ∑ x : G, (F x) ^ 2 := by
      intro i
      exact Equiv.sum_comp (Equiv.subRight (i • b)) (fun y => (F y) ^ 2)
    simp_rw [hshift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hoff :
      ∑ x : G, 2 * ∑ p ∈ Finset.Icc 1 (N - 1),
          ∑ j ∈ Finset.range (N - p), F (x - (j + p) • b) * F (x - j • b) =
        2 * ∑ p ∈ Finset.Icc 1 (N - 1),
          ((N - p : ℕ) : ℝ) * ∑ x : G, F x * F (x + p • b) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    have hshift2 :
        ∀ j : ℕ,
          ∑ x : G, F (x - (j + p) • b) * F (x - j • b) =
            ∑ y : G, F y * F (y + p • b) := by
      intro j
      have heq :
          (fun x : G => F (x - (j + p) • b) * F (x - j • b)) =
            (fun y : G => F y * F (y + p • b)) ∘ Equiv.subRight ((j + p) • b) := by
        ext x
        simp only [Function.comp_apply, Equiv.subRight_apply, add_nsmul]
        have hsub : x - (j • b + p • b) + p • b = x - j • b := by abel
        rw [hsub]
      rw [heq]
      exact Equiv.sum_comp (Equiv.subRight ((j + p) • b)) (fun y => F y * F (y + p • b))
    simp_rw [hshift2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hdiag, hoff]

/-- **Discrete Finite-Sum Fejér Kernel `L²` Identity (`1 / N` divided form, `1 ≤ N`)**. -/
theorem discrete_fejer_L2_sum_div_eq {G : Type*} [AddCommGroup G] [Fintype G]
    {N : ℕ} (hN : 1 ≤ N) (b : G) (F : G → ℝ) :
    ∑ x : G, (discreteShiftedAvg N b F x) ^ 2 =
      (1 / (N : ℝ)) *
        ((∑ x : G, (F x) ^ 2) +
          2 * ∑ p ∈ Finset.Icc 1 (N - 1),
            (1 - (p : ℝ) / (N : ℝ)) * ∑ x : G, F x * F (x + p • b)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  rw [discrete_fejer_L2_sum_eq]
  have hlag :
      ∑ p ∈ Finset.Icc 1 (N - 1),
          ((N - p : ℕ) : ℝ) * ∑ x : G, F x * F (x + p • b) =
        (N : ℝ) * ∑ p ∈ Finset.Icc 1 (N - 1),
          (1 - (p : ℝ) / (N : ℝ)) * ∑ x : G, F x * F (x + p • b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_le : p ≤ N := by
      have hp' := (Finset.mem_Icc.mp hp).2
      omega
    rw [Nat.cast_sub hp_le]
    field_simp [hN_ne]
  rw [hlag]
  field_simp [hN_ne]

/-- Square-integrability of a measurable `H : ℝ → ℝ` implies integrability of every product
of translates `y ↦ H (y - a) * H (y - b)` on `ℝ` (via `|u * v| ≤ (u² + v²) / 2`). -/
theorem integrable_mul_shifts_of_sq {H : ℝ → ℝ}
    (hm : Measurable H) (hsq : Integrable (fun y : ℝ => (H y) ^ 2)) (a b : ℝ) :
    Integrable (fun y : ℝ => H (y - a) * H (y - b)) := by
  have hma : Measurable (fun y : ℝ => H (y - a)) := hm.comp (measurable_sub_const a)
  have hmb : Measurable (fun y : ℝ => H (y - b)) := hm.comp (measurable_sub_const b)
  have hdom : Integrable (fun y : ℝ => ((H (y - a)) ^ 2 + (H (y - b)) ^ 2) / 2) :=
    ((hsq.comp_sub_right a).add (hsq.comp_sub_right b)).div_const 2
  refine hdom.mono' ((hma.mul hmb).aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (H (y - a) - H (y - b)), sq_nonneg (H (y - a) + H (y - b))]

/-- Square-integrability of `shiftedAvg N β H` when all pairwise products of translates of `H`
are integrable. -/
theorem integrable_shiftedAvg_sq {H : ℝ → ℝ}
    (hpair : ∀ a b : ℝ, Integrable (fun y : ℝ => H (y - a) * H (y - b)))
    (N : ℕ) (β : ℝ) :
    Integrable (fun y : ℝ => (shiftedAvg N β H y) ^ 2) := by
  have hpt :
      (fun y : ℝ => (shiftedAvg N β H y) ^ 2) =
        fun y : ℝ =>
          (1 / (N : ℝ) ^ 2) *
            ((∑ i ∈ Finset.range N, (H (y - (i : ℝ) * β)) ^ 2) +
              2 * ∑ p ∈ Finset.Icc 1 (N - 1),
                ∑ j ∈ Finset.range (N - p),
                  H (y - ((j + p : ℕ) : ℝ) * β) * H (y - (j : ℝ) * β)) := by
    ext y
    exact shiftedAvg_sq_eq N β H y
  rw [hpt]
  refine Integrable.const_mul ?_ _
  refine Integrable.add ?_ (Integrable.const_mul ?_ 2)
  · refine integrable_finsetSum _ fun i _ => ?_
    simpa only [sq] using hpair ((i : ℝ) * β) ((i : ℝ) * β)
  · refine integrable_finsetSum _ fun p _ => ?_
    exact integrable_finsetSum _ fun j _ => hpair (((j + p : ℕ) : ℝ) * β) ((j : ℝ) * β)

/-- **Lebesgue Bochner Integral Fejér Kernel `L²` Identity on `ℝ` (`1 / N^2` form,
pairwise-integrable hypothesis, `W1872` §4 Eq. (5))**. -/
theorem fejer_L2_integral_eq_of_integrable_mul {H : ℝ → ℝ}
    (hpair : ∀ a b : ℝ, Integrable (fun y : ℝ => H (y - a) * H (y - b)))
    (N : ℕ) (β : ℝ) :
    (∫ y : ℝ, (shiftedAvg N β H y) ^ 2) =
      (1 / (N : ℝ) ^ 2) *
        ((N : ℝ) * (∫ y : ℝ, (H y) ^ 2) +
          2 * ∑ p ∈ Finset.Icc 1 (N - 1),
            ((N - p : ℕ) : ℝ) * ∫ y : ℝ, H y * H (y + (p : ℝ) * β)) := by
  have hdiag_int :
      ∀ i ∈ Finset.range N, Integrable (fun y : ℝ => (H (y - (i : ℝ) * β)) ^ 2) := by
    intro i _
    simpa only [sq] using hpair ((i : ℝ) * β) ((i : ℝ) * β)
  have hinner_int :
      ∀ p : ℕ, ∀ j ∈ Finset.range (N - p),
        Integrable (fun y : ℝ => H (y - ((j + p : ℕ) : ℝ) * β) * H (y - (j : ℝ) * β)) := by
    intro p j _
    exact hpair (((j + p : ℕ) : ℝ) * β) ((j : ℝ) * β)
  have hoff_int :
      ∀ p ∈ Finset.Icc 1 (N - 1),
        Integrable (fun y : ℝ =>
          ∑ j ∈ Finset.range (N - p),
            H (y - ((j + p : ℕ) : ℝ) * β) * H (y - (j : ℝ) * β)) := by
    intro p _
    exact integrable_finsetSum _ (hinner_int p)
  simp_rw [shiftedAvg_sq_eq]
  rw [integral_const_mul]
  congr 1
  rw [integral_add (integrable_finsetSum _ hdiag_int)
    ((integrable_finsetSum _ hoff_int).const_mul 2)]
  have hdiag :
      (∫ y : ℝ, ∑ i ∈ Finset.range N, (H (y - (i : ℝ) * β)) ^ 2) =
        (N : ℝ) * ∫ y : ℝ, (H y) ^ 2 := by
    rw [integral_finsetSum _ hdiag_int]
    have hshift :
        ∀ i : ℕ, (∫ y : ℝ, (H (y - (i : ℝ) * β)) ^ 2) = ∫ y : ℝ, (H y) ^ 2 := by
      intro i
      exact integral_sub_right_eq_self (μ := volume) (fun y : ℝ => (H y) ^ 2) ((i : ℝ) * β)
    simp_rw [hshift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hoff :
      (∫ y : ℝ, 2 * ∑ p ∈ Finset.Icc 1 (N - 1),
          ∑ j ∈ Finset.range (N - p),
            H (y - ((j + p : ℕ) : ℝ) * β) * H (y - (j : ℝ) * β)) =
        2 * ∑ p ∈ Finset.Icc 1 (N - 1),
          ((N - p : ℕ) : ℝ) * ∫ y : ℝ, H y * H (y + (p : ℝ) * β) := by
    rw [integral_const_mul, integral_finsetSum _ hoff_int]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ (hinner_int p)]
    have hshift2 :
        ∀ j : ℕ,
          (∫ y : ℝ, H (y - ((j + p : ℕ) : ℝ) * β) * H (y - (j : ℝ) * β)) =
            ∫ y : ℝ, H y * H (y + (p : ℝ) * β) := by
      intro j
      have htr := integral_add_right_eq_self (μ := volume)
        (fun y : ℝ => H (y - ((j + p : ℕ) : ℝ) * β) * H (y - (j : ℝ) * β))
        (((j + p : ℕ) : ℝ) * β)
      rw [← htr]
      congr 1
      ext y
      push_cast
      ring_nf
    simp_rw [hshift2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hdiag, hoff]

/-- **Lebesgue Bochner Integral Fejér Kernel `L²` Identity on `ℝ` (`1 / N^2` form,
pure square-integrability hypothesis `H ∈ L²(ℝ)`, `W1872` §4 Eq. (5))**. -/
theorem fejer_L2_integral_eq {H : ℝ → ℝ}
    (hm : Measurable H) (hsq : Integrable (fun y : ℝ => (H y) ^ 2))
    (N : ℕ) (β : ℝ) :
    (∫ y : ℝ, (shiftedAvg N β H y) ^ 2) =
      (1 / (N : ℝ) ^ 2) *
        ((N : ℝ) * (∫ y : ℝ, (H y) ^ 2) +
          2 * ∑ p ∈ Finset.Icc 1 (N - 1),
            ((N - p : ℕ) : ℝ) * ∫ y : ℝ, H y * H (y + (p : ℝ) * β)) :=
  fejer_L2_integral_eq_of_integrable_mul (integrable_mul_shifts_of_sq hm hsq) N β

/-- **Lebesgue Bochner Integral Fejér Kernel `L²` Identity on `ℝ` (`1 / N` divided form,
`W1872` §4 Eq. (5))**:
For `1 ≤ N` and square-integrable measurable `H : ℝ → ℝ`,
`∫ y, (M H y)^2 = (1 / N) * (∫ H^2 + 2 * ∑_{p=1}^{N-1} (1 - p / N) * ∫ H(y) * H(y + p * β))`. -/
theorem fejer_L2_integral_div_eq {H : ℝ → ℝ}
    (hm : Measurable H) (hsq : Integrable (fun y : ℝ => (H y) ^ 2))
    {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    (∫ y : ℝ, (shiftedAvg N β H y) ^ 2) =
      (1 / (N : ℝ)) *
        ((∫ y : ℝ, (H y) ^ 2) +
          2 * ∑ p ∈ Finset.Icc 1 (N - 1),
            (1 - (p : ℝ) / (N : ℝ)) * ∫ y : ℝ, H y * H (y + (p : ℝ) * β)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  rw [fejer_L2_integral_eq hm hsq N β]
  have hlag :
      ∑ p ∈ Finset.Icc 1 (N - 1),
          ((N - p : ℕ) : ℝ) * (∫ y : ℝ, H y * H (y + (p : ℝ) * β)) =
        (N : ℝ) * ∑ p ∈ Finset.Icc 1 (N - 1),
          (1 - (p : ℝ) / (N : ℝ)) * (∫ y : ℝ, H y * H (y + (p : ℝ) * β)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_le : p ≤ N := by
      have hp' := (Finset.mem_Icc.mp hp).2
      omega
    rw [Nat.cast_sub hp_le]
    field_simp [hN_ne]
  rw [hlag]
  set I₀ := ∫ y : ℝ, (H y) ^ 2
  set S₁ := ∑ p ∈ Finset.Icc 1 (N - 1),
    (1 - (p : ℝ) / (N : ℝ)) * ∫ y : ℝ, H y * H (y + (p : ℝ) * β)
  field_simp [hN_ne]

/-- Left endpoint `max a u` of the interval of constancy `[a, b] ∩ [u, u + 1]`. -/
def constLeft (a : ℝ) (u : ℤ) : ℝ := max a (u : ℝ)

/-- Right endpoint `min b (u + 1)` of the interval of constancy `[a, b] ∩ [u, u + 1]`. -/
def constRight (b : ℝ) (u : ℤ) : ℝ := min b ((u : ℝ) + 1)

/-- Piecewise-constant integral `∫_{x ∈ [a, b]} D ⌊x⌋ dx` expressed as the exact finite sum
over intervals of constancy `u ∈ Ico ⌊a⌋ ⌈b⌉` (`integral(d, a, b, 0)` in
`check_separated_siblings.py` lines 204–208). -/
noncomputable def piecewiseFloorIntegral (D : ℤ → ℝ) (a b : ℝ) : ℝ :=
  ∑ u ∈ Finset.Ico ⌊a⌋ ⌈b⌉, D u * (constRight b u - constLeft a u)

/-- Half-unit odd-indicator integral `∑_{u ∈ Ico ⌊a⌋ ⌈b⌉} D u * max 0 (min (u + 1) b - max (u + 1/2) a)`
(`integral(d, a, b, 1)` in `check_separated_siblings.py` lines 204–208 & `W1872` §3 line 94). -/
noncomputable def halfUnitIntegral (D : ℤ → ℝ) (a b : ℝ) : ℝ :=
  ∑ u ∈ Finset.Ico ⌊a⌋ ⌈b⌉, D u * max 0 (min ((u : ℝ) + 1) b - max ((u : ℝ) + 1 / 2) a)

/-- Every active cell `u ∈ Ico ⌊a⌋ ⌈b⌉` has strictly positive length `constLeft a u < constRight b u`
when `a < b` (`assert r > l` in `test_band` line 234). -/
theorem constLeft_lt_constRight {a b : ℝ} (hab : a < b) {u : ℤ}
    (hu : u ∈ Finset.Ico ⌊a⌋ ⌈b⌉) :
    constLeft a u < constRight b u := by
  rw [Finset.mem_Ico] at hu
  unfold constLeft constRight
  have ha_lt : a < (u : ℝ) + 1 := by
    have h1 : a < (⌊a⌋ : ℝ) + 1 := Int.lt_floor_add_one a
    have h2 : (⌊a⌋ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
    linarith
  have hu_lt : (u : ℝ) < b := by
    have h1 : (⌈b⌉ : ℝ) < b + 1 := Int.ceil_lt_add_one b
    have h2 : u + 1 ≤ ⌈b⌉ := hu.2
    have h3 : (u : ℝ) + 1 ≤ (⌈b⌉ : ℝ) := by exact_mod_cast h2
    linarith
  exact max_lt (lt_min hab ha_lt) (lt_min hu_lt (by linarith))

/-- Telescoping sum over an integer interval `Finset.Ico L R` (`L ≤ R`). -/
theorem sum_Ico_int_sub (F : ℤ → ℝ) {L R : ℤ} (hLR : L ≤ R) :
    ∑ u ∈ Finset.Ico L R, (F (u + 1) - F u) = F R - F L := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hLR)
  have hR_eq : R = L + ((n : ℕ) : ℤ) := by linarith
  subst hR_eq
  clear hLR hn
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit :
        Finset.Ico L (L + ((k + 1 : ℕ) : ℤ)) =
          insert (L + (k : ℤ)) (Finset.Ico L (L + (k : ℤ))) := by
      ext u
      simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hnotMem : L + (k : ℤ) ∉ Finset.Ico L (L + (k : ℤ)) := by simp
    rw [hsplit, Finset.sum_insert hnotMem, ih]
    push_cast
    ring_nf

/-- Exact length conservation across intervals of constancy: for `a ≤ b`,
`∑_{u ∈ Ico ⌊a⌋ ⌈b⌉} (min b (u + 1) - max a u) = b - a`. -/
theorem sum_constRight_sub_constLeft {a b : ℝ} (hab : a ≤ b) :
    ∑ u ∈ Finset.Ico ⌊a⌋ ⌈b⌉, (constRight b u - constLeft a u) = b - a := by
  let clamp : ℤ → ℝ := fun u => min b (max a (u : ℝ))
  have hLR : ⌊a⌋ ≤ ⌈b⌉ := by
    have h1 : (⌊a⌋ : ℝ) ≤ (⌈b⌉ : ℝ) :=
      le_trans (Int.floor_le a) (le_trans hab (Int.le_ceil b))
    exact_mod_cast h1
  have hcongr :
      ∑ u ∈ Finset.Ico ⌊a⌋ ⌈b⌉, (constRight b u - constLeft a u) =
        ∑ u ∈ Finset.Ico ⌊a⌋ ⌈b⌉, (clamp (u + 1) - clamp u) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_Ico] at hu
    dsimp only [clamp, constRight, constLeft]
    have ha_le : a ≤ ((u + 1 : ℤ) : ℝ) := by
      have h1 : a < (⌊a⌋ : ℝ) + 1 := Int.lt_floor_add_one a
      have h2 : (⌊a⌋ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
      push_cast
      linarith
    have hu_le : (u : ℝ) ≤ b := by
      have h1 : (⌈b⌉ : ℝ) < b + 1 := Int.ceil_lt_add_one b
      have h2 : (u : ℝ) + 1 ≤ (⌈b⌉ : ℝ) := by exact_mod_cast (show u + 1 ≤ ⌈b⌉ by omega)
      linarith
    rw [max_eq_right ha_le, min_eq_right (max_le hab hu_le)]
    push_cast
    rfl
  rw [hcongr, sum_Ico_int_sub clamp hLR]
  dsimp only [clamp]
  rw [max_eq_left (Int.floor_le a), min_eq_right hab,
    max_eq_right (le_trans hab (Int.le_ceil b)), min_eq_left (Int.le_ceil b)]

/-- Exact length conservation for `[scale * z, scale * (z + 1)]`:
`∑_{u ∈ Ico ⌊scale * z⌋ ⌈scale * (z + 1)⌉} (r_u - l_u) = scale`
(and rescaled `area == 1` in `test_band` line 242). -/
theorem sum_scaled_constancy_lengths {scale : ℝ} (hscale : 0 ≤ scale) (z : ℤ) :
    ∑ u ∈ Finset.Ico ⌊scale * (z : ℝ)⌋ ⌈scale * ((z : ℝ) + 1)⌉,
      (constRight (scale * ((z : ℝ) + 1)) u - constLeft (scale * (z : ℝ)) u) = scale := by
  have hab : scale * (z : ℝ) ≤ scale * ((z : ℝ) + 1) := by linarith
  rw [sum_constRight_sub_constLeft hab]
  ring

theorem rescaled_constancy_area_eq_one {scale : ℝ} (hscale : 0 < scale) (z : ℤ) :
    scale⁻¹ *
      ∑ u ∈ Finset.Ico ⌊scale * (z : ℝ)⌋ ⌈scale * ((z : ℝ) + 1)⌉,
        (constRight (scale * ((z : ℝ) + 1)) u - constLeft (scale * (z : ℝ)) u) = 1 := by
  rw [sum_scaled_constancy_lengths (le_of_lt hscale) z, inv_mul_cancel₀ (ne_of_gt hscale)]

/-- For every real `x`, `⌈x⌉` equals either `⌊x⌋` or `⌊x⌋ + 1`. -/
theorem ceil_eq_floor_or_add_one (x : ℝ) :
    ⌈x⌉ = ⌊x⌋ ∨ ⌈x⌉ = ⌊x⌋ + 1 := by
  have h1 : ⌊x⌋ ≤ ⌈x⌉ := by
    have hr : (⌊x⌋ : ℝ) ≤ (⌈x⌉ : ℝ) := le_trans (Int.floor_le x) (Int.le_ceil x)
    exact_mod_cast hr
  have h2 : ⌈x⌉ ≤ ⌊x⌋ + 1 := by
    rw [Int.ceil_le]
    push_cast
    exact le_of_lt (Int.lt_floor_add_one x)
  omega

/-- Consecutive `Finset.Ico` split over `ℤ`. -/
theorem sum_Ico_int_consecutive (f : ℤ → ℝ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ u ∈ Finset.Ico a b, f u) + (∑ u ∈ Finset.Ico b c, f u) =
      ∑ u ∈ Finset.Ico a c, f u := by
  rw [← Finset.sum_union]
  · congr 1
    ext u
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  · rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [Finset.mem_Ico] at hu1 hu2
    omega

/-- Unscaled two-endpoint discretization bound: for any `[a, b]` with `1 ≤ b - a` and
any `D : ℤ → ℝ` with `∀ u, |D u| ≤ 1`,
`|piecewiseFloorIntegral D a b - ∑_{u ∈ Ico ⌈a⌉ ⌈b⌉} D u| ≤ 2`. -/
theorem abs_piecewiseFloorIntegral_sub_sum_Ico_le_two {D : ℤ → ℝ}
    (hD : ∀ u : ℤ, |D u| ≤ 1) {a b : ℝ} (hab1 : 1 ≤ b - a) :
    |piecewiseFloorIntegral D a b - ∑ u ∈ Finset.Ico ⌈a⌉ ⌈b⌉, D u| ≤ 2 := by
  unfold piecewiseFloorIntegral
  have hfa_ca : ⌊a⌋ ≤ ⌈a⌉ := by
    have hr : (⌊a⌋ : ℝ) ≤ (⌈a⌉ : ℝ) := le_trans (Int.floor_le a) (Int.le_ceil a)
    exact_mod_cast hr
  have hca_fb : ⌈a⌉ ≤ ⌊b⌋ := by
    rw [Int.le_floor]
    have h1 : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
    linarith
  have hfb_cb : ⌊b⌋ ≤ ⌈b⌉ := by
    have hr : (⌊b⌋ : ℝ) ≤ (⌈b⌉ : ℝ) := le_trans (Int.floor_le b) (Int.le_ceil b)
    exact_mod_cast hr
  have hsplit_exact :
      ∑ u ∈ Finset.Ico ⌊a⌋ ⌈b⌉, D u * (constRight b u - constLeft a u) =
        (∑ u ∈ Finset.Ico ⌊a⌋ ⌈a⌉, D u * (constRight b u - constLeft a u)) +
          ((∑ u ∈ Finset.Ico ⌈a⌉ ⌊b⌋, D u * (constRight b u - constLeft a u)) +
            (∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, D u * (constRight b u - constLeft a u))) := by
    rw [sum_Ico_int_consecutive _ hca_fb hfb_cb,
      sum_Ico_int_consecutive _ hfa_ca (le_trans hca_fb hfb_cb)]
  have hsplit_raw :
      ∑ u ∈ Finset.Ico ⌈a⌉ ⌈b⌉, D u =
        (∑ u ∈ Finset.Ico ⌈a⌉ ⌊b⌋, D u) + (∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, D u) :=
    (sum_Ico_int_consecutive _ hca_fb hfb_cb).symm
  have hint_eq :
      ∑ u ∈ Finset.Ico ⌈a⌉ ⌊b⌋, D u * (constRight b u - constLeft a u) =
        ∑ u ∈ Finset.Ico ⌈a⌉ ⌊b⌋, D u := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_Ico] at hu
    unfold constRight constLeft
    have ha_le : a ≤ (u : ℝ) :=
      le_trans (Int.le_ceil a) (by exact_mod_cast hu.1)
    have hu1_le : (u : ℝ) + 1 ≤ b := by
      have hu1 : u + 1 ≤ ⌊b⌋ := hu.2
      exact le_trans (by exact_mod_cast hu1) (Int.floor_le b)
    rw [max_eq_right ha_le, min_eq_right hu1_le]
    ring
  rw [hsplit_exact, hsplit_raw, hint_eq]
  have hdiff :
      (∑ u ∈ Finset.Ico ⌊a⌋ ⌈a⌉, D u * (constRight b u - constLeft a u)) +
          ((∑ u ∈ Finset.Ico ⌈a⌉ ⌊b⌋, D u) +
            ∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, D u * (constRight b u - constLeft a u)) -
        ((∑ u ∈ Finset.Ico ⌈a⌉ ⌊b⌋, D u) + ∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, D u) =
      (∑ u ∈ Finset.Ico ⌊a⌋ ⌈a⌉, D u * (constRight b u - constLeft a u)) +
        ∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, D u * (constRight b u - constLeft a u - 1) := by
    have halg :
        (∑ u ∈ Finset.Ico ⌊a⌋ ⌈a⌉, D u * (constRight b u - constLeft a u)) +
            ((∑ u ∈ Finset.Ico ⌈a⌉ ⌊b⌋, D u) +
              ∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, D u * (constRight b u - constLeft a u)) -
          ((∑ u ∈ Finset.Ico ⌈a⌉ ⌊b⌋, D u) + ∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, D u) =
        (∑ u ∈ Finset.Ico ⌊a⌋ ⌈a⌉, D u * (constRight b u - constLeft a u)) +
          ((∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, D u * (constRight b u - constLeft a u)) -
            ∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, D u) := by
      ring
    rw [halg, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [hdiff]
  have hleft :
      |∑ u ∈ Finset.Ico ⌊a⌋ ⌈a⌉, D u * (constRight b u - constLeft a u)| ≤ 1 := by
    rcases ceil_eq_floor_or_add_one a with hca | hca
    · rw [hca]
      simp
    · have hsingle : Finset.Ico ⌊a⌋ (⌊a⌋ + 1) = {⌊a⌋} := by
        ext u
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hca, hsingle, Finset.sum_singleton, abs_mul]
      unfold constRight constLeft
      have hlen_nonneg : 0 ≤ min b ((⌊a⌋ : ℝ) + 1) - max a (⌊a⌋ : ℝ) := by
        rw [max_eq_left (Int.floor_le a)]
        have hmin : a ≤ min b ((⌊a⌋ : ℝ) + 1) :=
          le_min (by linarith) (le_of_lt (Int.lt_floor_add_one a))
        linarith
      have hlen_le_one : min b ((⌊a⌋ : ℝ) + 1) - max a (⌊a⌋ : ℝ) ≤ 1 := by
        rw [max_eq_left (Int.floor_le a)]
        have hmin : min b ((⌊a⌋ : ℝ) + 1) ≤ (⌊a⌋ : ℝ) + 1 := min_le_right _ _
        have hfl : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
        linarith
      calc
        |D ⌊a⌋| * |min b ((⌊a⌋ : ℝ) + 1) - max a (⌊a⌋ : ℝ)|
          = |D ⌊a⌋| * (min b ((⌊a⌋ : ℝ) + 1) - max a (⌊a⌋ : ℝ)) := by
            rw [abs_of_nonneg hlen_nonneg]
        _ ≤ 1 * 1 := mul_le_mul (hD ⌊a⌋) hlen_le_one hlen_nonneg (by norm_num)
        _ = 1 := mul_one 1
  have hright :
      |∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, D u * (constRight b u - constLeft a u - 1)| ≤ 1 := by
    rcases ceil_eq_floor_or_add_one b with hcb | hcb
    · rw [hcb]
      simp
    · have hsingle : Finset.Ico ⌊b⌋ (⌊b⌋ + 1) = {⌊b⌋} := by
        ext u
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hcb, hsingle, Finset.sum_singleton, abs_mul]
      unfold constRight constLeft
      have ha_le_fb : a ≤ (⌊b⌋ : ℝ) :=
        le_trans (Int.le_ceil a) (by exact_mod_cast hca_fb)
      have hb_le_fb1 : b ≤ (⌊b⌋ : ℝ) + 1 := le_of_lt (Int.lt_floor_add_one b)
      rw [max_eq_right ha_le_fb, min_eq_left hb_le_fb1]
      have habs_len : |b - (⌊b⌋ : ℝ) - 1| ≤ 1 := by
        rw [abs_le]
        have hfl : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
        constructor <;> linarith
      calc
        |D ⌊b⌋| * |b - (⌊b⌋ : ℝ) - 1| ≤ 1 * 1 :=
          mul_le_mul (hD ⌊b⌋) habs_len (abs_nonneg _) (by norm_num)
        _ = 1 := mul_one 1
  calc
    |(∑ u ∈ Finset.Ico ⌊a⌋ ⌈a⌉, D u * (constRight b u - constLeft a u)) +
        ∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, D u * (constRight b u - constLeft a u - 1)|
      ≤ |∑ u ∈ Finset.Ico ⌊a⌋ ⌈a⌉, D u * (constRight b u - constLeft a u)| +
          |∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, D u * (constRight b u - constLeft a u - 1)| :=
        abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add hleft hright
    _ = 2 := by norm_num

/-- **General Scaled Endpoint Discretization Bound (`W1872` §4 line 137 & `test_band`
lines 243–245)**:
For any `scale : ℝ` with `1 ≤ scale`, bounded `D : ℤ → ℝ` (`∀ u, |D u| ≤ 1`), and `z : ℤ`,
`|scale⁻¹ * ∑_{u ∈ Ico ⌊scale * z⌋ ⌈scale * (z + 1)⌉} D u * (r_u - l_u)
  - scale⁻¹ * ∑_{u ∈ Ico ⌈scale * z⌉ ⌈scale * (z + 1)⌉} D u| ≤ 2 / scale`. -/
theorem scaled_endpoint_discretization_bound {scale : ℝ} (hscale : 1 ≤ scale)
    {D : ℤ → ℝ} (hD : ∀ u : ℤ, |D u| ≤ 1) (z : ℤ) :
    |scale⁻¹ * piecewiseFloorIntegral D (scale * (z : ℝ)) (scale * ((z : ℝ) + 1)) -
        scale⁻¹ * ∑ u ∈ Finset.Ico ⌈scale * (z : ℝ)⌉ ⌈scale * ((z : ℝ) + 1)⌉, D u| ≤
      2 / scale := by
  have hpos : 0 < scale := lt_of_lt_of_le zero_lt_one hscale
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hpos))
  apply abs_piecewiseFloorIntegral_sub_sum_Ico_le_two hD
  linarith

/-- **`(4 / 3)^p` Endpoint Discretization Bound (`W1872` §4 line 137 & `test_band`
lines 227–245)**:
Instantiation of `scaled_endpoint_discretization_bound` to `scale = (4 / 3 : ℝ) ^ p`. -/
theorem fourThirds_endpoint_discretization_bound (p : ℕ)
    {D : ℤ → ℝ} (hD : ∀ u : ℤ, |D u| ≤ 1) (z : ℤ) :
    |(((4 / 3 : ℝ) ^ p))⁻¹ *
          piecewiseFloorIntegral D (((4 / 3 : ℝ) ^ p) * (z : ℝ))
            (((4 / 3 : ℝ) ^ p) * ((z : ℝ) + 1)) -
        (((4 / 3 : ℝ) ^ p))⁻¹ *
          ∑ u ∈ Finset.Ico ⌈((4 / 3 : ℝ) ^ p) * (z : ℝ)⌉
              ⌈((4 / 3 : ℝ) ^ p) * ((z : ℝ) + 1)⌉, D u| ≤
      2 / ((4 / 3 : ℝ) ^ p) := by
  apply scaled_endpoint_discretization_bound _ hD z
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4 / 3)

/-- Half-unit odd-indicator comparison (`W1872` §3 line 98 & `test_band` line 216):
for any `[a, b]` with `1 ≤ b - a` and `∀ u, |D u| ≤ 1`,
`|halfUnitIntegral D a b - piecewiseFloorIntegral D a b / 2| ≤ 1`. -/
theorem abs_halfUnitIntegral_sub_half_le_one {D : ℤ → ℝ}
    (hD : ∀ u : ℤ, |D u| ≤ 1) {a b : ℝ} (hab1 : 1 ≤ b - a) :
    |halfUnitIntegral D a b - piecewiseFloorIntegral D a b / 2| ≤ 1 := by
  unfold halfUnitIntegral piecewiseFloorIntegral
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  have hfa_ca : ⌊a⌋ ≤ ⌈a⌉ := by
    have hr : (⌊a⌋ : ℝ) ≤ (⌈a⌉ : ℝ) := le_trans (Int.floor_le a) (Int.le_ceil a)
    exact_mod_cast hr
  have hca_fb : ⌈a⌉ ≤ ⌊b⌋ := by
    rw [Int.le_floor]
    have h1 : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
    linarith
  have hfb_cb : ⌊b⌋ ≤ ⌈b⌉ := by
    have hr : (⌊b⌋ : ℝ) ≤ (⌈b⌉ : ℝ) := le_trans (Int.floor_le b) (Int.le_ceil b)
    exact_mod_cast hr
  let g : ℤ → ℝ := fun u =>
    D u * max 0 (min ((u : ℝ) + 1) b - max ((u : ℝ) + 1 / 2) a) -
      D u * (constRight b u - constLeft a u) / 2
  have hcell_half : ∀ u ∈ Finset.Ico ⌊a⌋ ⌈b⌉, |g u| ≤ 1 / 2 := by
    intro u hu
    rw [Finset.mem_Ico] at hu
    dsimp only [g, constRight, constLeft]
    have hfact :
        D u * max 0 (min ((u : ℝ) + 1) b - max ((u : ℝ) + 1 / 2) a) -
          D u * (min b ((u : ℝ) + 1) - max a (u : ℝ)) / 2 =
        D u * (max 0 (min ((u : ℝ) + 1) b - max ((u : ℝ) + 1 / 2) a) -
          (min ((u : ℝ) + 1) b - max (u : ℝ) a) / 2) := by
      rw [min_comm b, max_comm a]
      ring
    rw [hfact, abs_mul]
    have ha_lt_u1 : a < (u : ℝ) + 1 := by
      have h1 : a < (⌊a⌋ : ℝ) + 1 := Int.lt_floor_add_one a
      have h2 : (⌊a⌋ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
      linarith
    have hu_lt_b : (u : ℝ) < b := by
      have h1 : (⌈b⌉ : ℝ) < b + 1 := Int.ceil_lt_add_one b
      have h2 : (u : ℝ) + 1 ≤ (⌈b⌉ : ℝ) := by exact_mod_cast (show u + 1 ≤ ⌈b⌉ by omega)
      linarith
    set R := min ((u : ℝ) + 1) b
    set L₀ := max (u : ℝ) a
    set L₁ := max ((u : ℝ) + 1 / 2) a
    have hL₀_le_R : L₀ ≤ R :=
      le_of_lt (max_lt (lt_min (by linarith) hu_lt_b) (lt_min ha_lt_u1 (by linarith)))
    have hR_le_u1 : R ≤ (u : ℝ) + 1 := min_le_left _ _
    have hu_le_L₀ : (u : ℝ) ≤ L₀ := le_max_left _ _
    have hL₀_le_L₁ : L₀ ≤ L₁ := max_le_max (by linarith) le_rfl
    have hL₁_le : L₁ ≤ L₀ + 1 / 2 :=
      max_le (by linarith) (by linarith [le_max_right (u : ℝ) a])
    have hw_bound : |max 0 (R - L₁) - (R - L₀) / 2| ≤ 1 / 2 := by
      rw [abs_le]
      rcases le_total 0 (R - L₁) with hpos | hneg
      · rw [max_eq_right hpos]
        constructor <;> linarith
      · rw [max_eq_left hneg]
        constructor <;> linarith
    calc
      |D u| * |max 0 (R - L₁) - (R - L₀) / 2| ≤ 1 * (1 / 2) :=
        mul_le_mul (hD u) hw_bound (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := one_mul _
  have hint_zero : ∀ u ∈ Finset.Ico ⌈a⌉ ⌊b⌋, g u = 0 := by
    intro u hu
    rw [Finset.mem_Ico] at hu
    dsimp only [g, constRight, constLeft]
    have ha_le : a ≤ (u : ℝ) := le_trans (Int.le_ceil a) (by exact_mod_cast hu.1)
    have hu1_le : (u : ℝ) + 1 ≤ b :=
      le_trans (by exact_mod_cast (show u + 1 ≤ ⌊b⌋ from hu.2)) (Int.floor_le b)
    rw [min_eq_left hu1_le, min_eq_right hu1_le, max_eq_right ha_le,
      max_eq_left (by linarith : a ≤ (u : ℝ) + 1 / 2)]
    have hhalf : max (0 : ℝ) ((u : ℝ) + 1 - ((u : ℝ) + 1 / 2)) = 1 / 2 := by
      have heq : (u : ℝ) + 1 - ((u : ℝ) + 1 / 2) = 1 / 2 := by ring
      rw [heq]
      norm_num
    rw [hhalf]
    ring
  have hsplit :
      ∑ u ∈ Finset.Ico ⌊a⌋ ⌈b⌉, g u =
        (∑ u ∈ Finset.Ico ⌊a⌋ ⌈a⌉, g u) +
          ((∑ u ∈ Finset.Ico ⌈a⌉ ⌊b⌋, g u) + (∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, g u)) := by
    rw [sum_Ico_int_consecutive _ hca_fb hfb_cb,
      sum_Ico_int_consecutive _ hfa_ca (le_trans hca_fb hfb_cb)]
  rw [show (∑ u ∈ Finset.Ico ⌊a⌋ ⌈b⌉,
        (D u * max 0 (min ((u : ℝ) + 1) b - max ((u : ℝ) + 1 / 2) a) -
          D u * (constRight b u - constLeft a u) / 2)) = ∑ u ∈ Finset.Ico ⌊a⌋ ⌈b⌉, g u from rfl,
    hsplit, Finset.sum_eq_zero hint_zero, zero_add]
  have hleft : |∑ u ∈ Finset.Ico ⌊a⌋ ⌈a⌉, g u| ≤ 1 / 2 := by
    rcases ceil_eq_floor_or_add_one a with hca | hca
    · rw [hca]
      simp
    · have hsingle : Finset.Ico ⌊a⌋ (⌊a⌋ + 1) = {⌊a⌋} := by
        ext u
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hca, hsingle, Finset.sum_singleton]
      apply hcell_half
      rw [Finset.mem_Ico]
      exact ⟨le_rfl, lt_of_lt_of_le (by omega : ⌊a⌋ < ⌈a⌉) (le_trans hca_fb hfb_cb)⟩
  have hright : |∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, g u| ≤ 1 / 2 := by
    rcases ceil_eq_floor_or_add_one b with hcb | hcb
    · rw [hcb]
      simp
    · have hsingle : Finset.Ico ⌊b⌋ (⌊b⌋ + 1) = {⌊b⌋} := by
        ext u
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hcb, hsingle, Finset.sum_singleton]
      apply hcell_half
      rw [Finset.mem_Ico]
      exact ⟨le_trans hfa_ca hca_fb, by omega⟩
  calc
    |(∑ u ∈ Finset.Ico ⌊a⌋ ⌈a⌉, g u) + ∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, g u|
      ≤ |∑ u ∈ Finset.Ico ⌊a⌋ ⌈a⌉, g u| + |∑ u ∈ Finset.Ico ⌊b⌋ ⌈b⌉, g u| := abs_add_le _ _
    _ ≤ 1 / 2 + 1 / 2 := add_le_add hleft hright
    _ = 1 := by norm_num

/-! ## Section 3: Adversarial `2 ρ N + 2` Lag-Deletion, Absorption, & Double-Markov -/

/-- Any finite subset `Del : Finset ℕ` has `∑_{p ∈ Del} f p ≤ ∑_{p ∈ range Del.card} f p`
for every antitone `f : ℕ → ℝ`. -/
theorem sum_finset_le_sum_range_card_of_antitone {f : ℕ → ℝ} (hf : Antitone f)
    (Del : Finset ℕ) :
    ∑ p ∈ Del, f p ≤ ∑ p ∈ Finset.range Del.card, f p := by
  suffices h : ∀ n : ℕ, ∀ s : Finset ℕ, s.card = n →
      ∑ p ∈ s, f p ≤ ∑ p ∈ Finset.range n, f p from h Del.card Del rfl
  intro n
  induction n with
  | zero =>
    intro s hs
    rw [Finset.card_eq_zero.mp hs]
    simp
  | succ m ih =>
    intro s hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let M := s.max' hne
    have hM_mem : M ∈ s := Finset.max'_mem s hne
    have hcard_erase : (s.erase M).card = m := by
      rw [Finset.card_erase_of_mem hM_mem, hs]
      omega
    have hsub : s.erase M ⊆ Finset.range M := by
      intro p hp
      rw [Finset.mem_range]
      exact Finset.lt_max'_of_mem_erase_max' s hne hp
    have hm_le_M : m ≤ M := by
      have hc := Finset.card_le_card hsub
      simpa [hcard_erase] using hc
    rw [← Finset.insert_erase hM_mem,
      Finset.sum_insert (Finset.notMem_erase M s), Finset.sum_range_succ]
    linarith [ih (s.erase M) hcard_erase, hf hm_le_M]

/-- For any non-negative antitone `f : ℕ → ℝ` and any `Del : Finset ℕ` with `#Del ≤ K`,
`∑_{p ∈ Del} f p ≤ ∑_{p ∈ range K} f p`. -/
theorem sum_finset_le_sum_range_of_antitone {f : ℕ → ℝ}
    (hf_nonneg : ∀ p : ℕ, 0 ≤ f p) (hf_anti : Antitone f)
    {Del : Finset ℕ} {K : ℕ} (hcard : Del.card ≤ K) :
    ∑ p ∈ Del, f p ≤ ∑ p ∈ Finset.range K, f p := by
  calc
    ∑ p ∈ Del, f p ≤ ∑ p ∈ Finset.range Del.card, f p :=
      sum_finset_le_sum_range_card_of_antitone hf_anti Del
    _ ≤ ∑ p ∈ Finset.range K, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard) fun p _ _ => hf_nonneg p

/-- Elementary reciprocal square-root telescoping step:
`1 / √(1 + p) ≤ 2 * (√(p + 1) - √p)`. -/
theorem inv_sqrt_one_add_le_two_mul_sub (p : ℕ) :
    1 / Real.sqrt (1 + (p : ℝ)) ≤ 2 * (Real.sqrt ((p : ℝ) + 1) - Real.sqrt (p : ℝ)) := by
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hs1_pos : 0 < Real.sqrt ((p : ℝ) + 1) := Real.sqrt_pos.mpr hp1_pos
  have hs0_le_s1 : Real.sqrt (p : ℝ) ≤ Real.sqrt ((p : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hdiff :
      (Real.sqrt ((p : ℝ) + 1) - Real.sqrt (p : ℝ)) *
        (Real.sqrt ((p : ℝ) + 1) + Real.sqrt (p : ℝ)) = 1 := by
    have hsq :
        (Real.sqrt ((p : ℝ) + 1) - Real.sqrt (p : ℝ)) *
            (Real.sqrt ((p : ℝ) + 1) + Real.sqrt (p : ℝ)) =
          (Real.sqrt ((p : ℝ) + 1)) ^ 2 - (Real.sqrt (p : ℝ)) ^ 2 := by ring
    rw [hsq, Real.sq_sqrt (le_of_lt hp1_pos), Real.sq_sqrt hp_nonneg]
    ring
  rw [add_comm (1 : ℝ) (p : ℝ), div_le_iff₀ hs1_pos]
  nlinarith

/-- Sum of `1 / √(1 + p)` over `p ∈ range K` is at most `2 * √K`. -/
theorem sum_range_inv_sqrt_one_add_le (K : ℕ) :
    ∑ p ∈ Finset.range K, (1 / Real.sqrt (1 + (p : ℝ))) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith [inv_sqrt_one_add_le_two_mul_sub K]

/-- **Lag-Deletion Square-Root Bound (`W1872` §4 lines 127–135)**:
For any non-negative sequence `x : ℕ → ℝ` satisfying `x p ≤ c₀ / √(1 + p)` and **any**
subset `Del ⊆ Finset.range N` of cardinality `#Del ≤ K`,
`∑_{p ∈ Del} x p ≤ ∑_{p ∈ range K} c₀ / √(1 + p) ≤ 2 * c₀ * √K`. -/
theorem sum_del_le_two_mul_sqrt {x : ℕ → ℝ} {c₀ : ℝ}
    (hx_nonneg : ∀ p : ℕ, 0 ≤ x p)
    (hx_ub : ∀ p : ℕ, x p ≤ c₀ / Real.sqrt (1 + (p : ℝ)))
    {N K : ℕ} {Del : Finset ℕ} (_hDel : Del ⊆ Finset.range N) (hcard : Del.card ≤ K) :
    (∑ p ∈ Del, x p ≤ ∑ p ∈ Finset.range K, c₀ / Real.sqrt (1 + (p : ℝ))) ∧
      (∑ p ∈ Finset.range K, c₀ / Real.sqrt (1 + (p : ℝ)) ≤ 2 * c₀ * Real.sqrt (K : ℝ)) := by
  have hc₀ : 0 ≤ c₀ := by
    have h0 := le_trans (hx_nonneg 0) (hx_ub 0)
    simpa using h0
  let f : ℕ → ℝ := fun p => c₀ / Real.sqrt (1 + (p : ℝ))
  have hf_nonneg : ∀ p : ℕ, 0 ≤ f p := fun p =>
    div_nonneg hc₀ (Real.sqrt_nonneg _)
  have hf_anti : Antitone f := by
    intro p₁ p₂ hp
    dsimp only [f]
    have hp1 : (0 : ℝ) < 1 + (p₁ : ℝ) := by positivity
    have hle : 1 + (p₁ : ℝ) ≤ 1 + (p₂ : ℝ) := by
      have hcast : (p₁ : ℝ) ≤ (p₂ : ℝ) := Nat.cast_le.mpr hp
      linarith
    exact div_le_div_of_nonneg_left hc₀ (Real.sqrt_pos.mpr hp1) (Real.sqrt_le_sqrt hle)
  constructor
  · calc
      ∑ p ∈ Del, x p ≤ ∑ p ∈ Del, f p :=
        Finset.sum_le_sum fun p _ => hx_ub p
      _ ≤ ∑ p ∈ Finset.range K, f p :=
        sum_finset_le_sum_range_of_antitone hf_nonneg hf_anti hcard
  · have hfactor :
        ∑ p ∈ Finset.range K, (c₀ / Real.sqrt (1 + (p : ℝ))) =
          c₀ * ∑ p ∈ Finset.range K, (1 / Real.sqrt (1 + (p : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [hfactor, mul_assoc]
    have h2 :
        c₀ * (∑ p ∈ Finset.range K, (1 / Real.sqrt (1 + (p : ℝ)))) ≤
          c₀ * (2 * Real.sqrt (K : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_range_inv_sqrt_one_add_le K) hc₀
    linarith

/-- **Uniform Adversarial Lag-Deletion Bound (`W1872` §4 Eq. (6))**:
Even when the deleted lag set `Del z ⊆ Finset.range N` (`#(Del z) ≤ K`, e.g. `K ≤ 2 ρ N + 2`)
depends **arbitrarily** on the first parent `z` and on every observed sign, if
`|V z p| ≤ c₀ / √(1 + p)` (`0 ≤ c₀`), the total weighted contribution of all discarded lags is
at most `(2 * c₀ * √K / N) * ∑_{z ∈ Z} |D z| / z`. -/
theorem adversarial_lag_deletion_bound (Z : Finset ℕ) (D_val : ℕ → ℝ) (V : ℕ → ℕ → ℝ)
    (Del : ℕ → Finset ℕ) {N K : ℕ} (hN : 1 ≤ N) {c₀ : ℝ} (_hc₀ : 0 ≤ c₀)
    (hDel_sub : ∀ z ∈ Z, Del z ⊆ Finset.range N)
    (hDel_card : ∀ z ∈ Z, (Del z).card ≤ K)
    (hV : ∀ z ∈ Z, ∀ p : ℕ, |V z p| ≤ c₀ / Real.sqrt (1 + (p : ℝ))) :
    (1 / (N : ℝ)) *
        ∑ z ∈ Z, (|D_val z| / (z : ℝ)) *
          ∑ p ∈ Del z, (1 - (p : ℝ) / (N : ℝ)) * |V z p| ≤
      (2 * c₀ * Real.sqrt (K : ℝ) / (N : ℝ)) * ∑ z ∈ Z, |D_val z| / (z : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hper_z :
      ∀ z ∈ Z,
        ∑ p ∈ Del z, (1 - (p : ℝ) / (N : ℝ)) * |V z p| ≤
          2 * c₀ * Real.sqrt (K : ℝ) := by
    intro z hz
    have hw_le :
        ∑ p ∈ Del z, (1 - (p : ℝ) / (N : ℝ)) * |V z p| ≤
          ∑ p ∈ Del z, |V z p| := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_lt : p < N := Finset.mem_range.mp (hDel_sub z hz hp)
      have hp_cast : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_lt hp_lt)
      have hcoeff_le : 1 - (p : ℝ) / (N : ℝ) ≤ 1 := by
        have hdiv : 0 ≤ (p : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg p) (le_of_lt hN_pos)
        linarith
      calc
        (1 - (p : ℝ) / (N : ℝ)) * |V z p| ≤ 1 * |V z p| :=
          mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)
        _ = |V z p| := one_mul _
    obtain ⟨h1, h2⟩ := sum_del_le_two_mul_sqrt (fun p => abs_nonneg (V z p))
      (hV z hz) (hDel_sub z hz) (hDel_card z hz)
    exact le_trans hw_le (le_trans h1 h2)
  have hsum_le :
      ∑ z ∈ Z, (|D_val z| / (z : ℝ)) *
          ∑ p ∈ Del z, (1 - (p : ℝ) / (N : ℝ)) * |V z p| ≤
        ∑ z ∈ Z, (|D_val z| / (z : ℝ)) * (2 * c₀ * Real.sqrt (K : ℝ)) := by
    refine Finset.sum_le_sum fun z hz => ?_
    exact mul_le_mul_of_nonneg_left (hper_z z hz)
      (div_nonneg (abs_nonneg _) (Nat.cast_nonneg z))
  calc
    (1 / (N : ℝ)) *
        ∑ z ∈ Z, (|D_val z| / (z : ℝ)) *
          ∑ p ∈ Del z, (1 - (p : ℝ) / (N : ℝ)) * |V z p|
      ≤ (1 / (N : ℝ)) *
          ∑ z ∈ Z, (|D_val z| / (z : ℝ)) * (2 * c₀ * Real.sqrt (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 * c₀ * Real.sqrt (K : ℝ) / (N : ℝ)) * ∑ z ∈ Z, |D_val z| / (z : ℝ) := by
        rw [← Finset.sum_mul]
        ring

/-- Explicit `2 ρ N + 2` corollary of `adversarial_lag_deletion_bound` in terms of
`W1872` Eq. (6)'s band mass `S_m = m^(-1/2) * ∑_{z ∈ Z} |D z| / z`. -/
theorem adversarial_lag_deletion_2rhoN_add_2 (Z : Finset ℕ) (D_val : ℕ → ℝ)
    (V : ℕ → ℕ → ℝ) (Del : ℕ → Finset ℕ) {N K m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {c₀ ρ : ℝ} (hc₀ : 0 ≤ c₀) (_hρ : 0 ≤ ρ)
    (hK : (K : ℝ) ≤ 2 * ρ * (N : ℝ) + 2)
    (hDel_sub : ∀ z ∈ Z, Del z ⊆ Finset.range N)
    (hDel_card : ∀ z ∈ Z, (Del z).card ≤ K)
    (hV : ∀ z ∈ Z, ∀ p : ℕ, |V z p| ≤ c₀ / Real.sqrt (1 + (p : ℝ))) :
    let S_m := (Real.sqrt (m : ℝ))⁻¹ * ∑ z ∈ Z, |D_val z| / (z : ℝ)
    (1 / (N : ℝ)) *
        ∑ z ∈ Z, (|D_val z| / (z : ℝ)) *
          ∑ p ∈ Del z, (1 - (p : ℝ) / (N : ℝ)) * |V z p| ≤
      (2 * c₀ * Real.sqrt (m : ℝ) * Real.sqrt (2 * ρ * (N : ℝ) + 2) / (N : ℝ)) * S_m := by
  intro S_m
  have hm_pos : 0 < Real.sqrt (m : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbase := adversarial_lag_deletion_bound Z D_val V Del hN hc₀ hDel_sub hDel_card hV
  have hsqrtK : Real.sqrt (K : ℝ) ≤ Real.sqrt (2 * ρ * (N : ℝ) + 2) :=
    Real.sqrt_le_sqrt hK
  have hsum_nonneg : 0 ≤ ∑ z ∈ Z, |D_val z| / (z : ℝ) :=
    Finset.sum_nonneg fun z _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg z)
  have hSm_eq :
      ∑ z ∈ Z, |D_val z| / (z : ℝ) = Real.sqrt (m : ℝ) * S_m := by
    dsimp only [S_m]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hm_pos), one_mul]
  calc
    (1 / (N : ℝ)) *
        ∑ z ∈ Z, (|D_val z| / (z : ℝ)) *
          ∑ p ∈ Del z, (1 - (p : ℝ) / (N : ℝ)) * |V z p|
      ≤ (2 * c₀ * Real.sqrt (K : ℝ) / (N : ℝ)) * ∑ z ∈ Z, |D_val z| / (z : ℝ) := hbase
    _ ≤ (2 * c₀ * Real.sqrt (2 * ρ * (N : ℝ) + 2) / (N : ℝ)) *
          ∑ z ∈ Z, |D_val z| / (z : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hsum_nonneg
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrtK (by linarith)) (le_of_lt hN_pos)
    _ = (2 * c₀ * Real.sqrt (m : ℝ) * Real.sqrt (2 * ρ * (N : ℝ) + 2) / (N : ℝ)) * S_m := by
        rw [hSm_eq]
        ring

/-- **Self-Bounding Linear Absorption Theorem (`W1872` §4 line 142 → §1 Eq. (1))**:
If `S ≤ C * C_cal + C' * E_n + C'' * θ * S + err` with `0 < C` and `C'' * θ < 1`,
absorbing `C'' * θ * S` into the left-hand side yields
`((1 - C'' * θ) / C) * S ≤ C_cal + (C' / C) * E_n + err / C` with positive leading constant
`(1 - C'' * θ) / C > 0`. -/
theorem self_bounding_absorption {S C C_cal C' E_n C'' θ err : ℝ}
    (hC : 0 < C) (hθ : C'' * θ < 1)
    (hineq : S ≤ C * C_cal + C' * E_n + C'' * θ * S + err) :
    0 < (1 - C'' * θ) / C ∧
      ((1 - C'' * θ) / C) * S ≤ C_cal + (C' / C) * E_n + err / C := by
  have h1 : 0 < 1 - C'' * θ := by linarith
  refine ⟨div_pos h1 hC, ?_⟩
  have habs : (1 - C'' * θ) * S ≤ C * C_cal + C' * E_n + err := by linarith
  have hdiv : ((1 - C'' * θ) * S) / C ≤ (C * C_cal + C' * E_n + err) / C :=
    div_le_div_of_nonneg_right habs (le_of_lt hC)
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hlhs : ((1 - C'' * θ) * S) / C = ((1 - C'' * θ) / C) * S := by ring
  have hrhs : (C * C_cal + C' * E_n + err) / C = C_cal + (C' / C) * E_n + err / C := by
    field_simp [hC_ne]
  linarith

/-- **Quantitative Two-Stage Reverse-Markov / Double-Markov Positive-Fraction Theorem
(`W1872` §5 line 149)**:
Suppose `∑_{z ∈ Z} w_z * (N⁻¹ * ∑_{p ∈ R_z} X_{z,p}) ≥ c₁ * S` where `w_z ≥ 0`,
`∑_{z ∈ Z} w_z = S > 0`, `#(R_z) ≤ N` (`1 ≤ N`), `c₁ > 0`, and `X_{z,p} ≤ M₀` (`M₀ > 0`,
with **no** lower-bound or non-negativity restriction on the signed values `X_{z,p}`).
Then with explicit positive fraction `δ = c₁ / (4 * M₀) > 0`:
1. The subset `GoodZ` of parents `z ∈ Z` whose average satisfies
   `N⁻¹ * ∑_{p ∈ R_z} X_{z,p} ≥ 3 * c₁ / 4` carries at least `δ * S` of the `w`-mass;
2. Every parent `z ∈ GoodZ` has `#(R_z) > 0` and at least `δ * N` (hence at least `δ * #(R_z)`)
   retained lags `p ∈ R_z` where `X_{z,p} ≥ c₁ / 2`. -/
theorem double_markov_positive_fraction {α : Type*} [DecidableEq α]
    (Z : Finset α) (w : α → ℝ) (R : α → Finset ℕ) (X : α → ℕ → ℝ)
    {N : ℕ} (hN : 1 ≤ N) {S c₁ M₀ : ℝ}
    (hw_nonneg : ∀ z ∈ Z, 0 ≤ w z)
    (hw_sum : ∑ z ∈ Z, w z = S)
    (_hS : 0 < S) (hc₁ : 0 < c₁) (hM₀ : 0 < M₀)
    (hcard : ∀ z ∈ Z, (R z).card ≤ N)
    (hX_ub : ∀ z ∈ Z, ∀ p ∈ R z, X z p ≤ M₀)
    (havg : c₁ * S ≤ ∑ z ∈ Z, w z * ((1 / (N : ℝ)) * ∑ p ∈ R z, X z p)) :
    let δ := c₁ / (4 * M₀)
    let GoodZ := Z.filter (fun z => 3 * c₁ / 4 ≤ (1 / (N : ℝ)) * ∑ p ∈ R z, X z p)
    0 < δ ∧
      δ * S ≤ ∑ z ∈ GoodZ, w z ∧
      ∀ z ∈ GoodZ,
        0 < (R z).card ∧
          δ * (N : ℝ) ≤ (((R z).filter (fun p => c₁ / 2 ≤ X z p)).card : ℝ) ∧
          δ * ((R z).card : ℝ) ≤ (((R z).filter (fun p => c₁ / 2 ≤ X z p)).card : ℝ) := by
  classical
  intro δ GoodZ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hδ_pos : 0 < δ := div_pos hc₁ (by linarith)
  let A : α → ℝ := fun z => (1 / (N : ℝ)) * ∑ p ∈ R z, X z p
  have hA_ub : ∀ z ∈ Z, A z ≤ M₀ := by
    intro z hz
    dsimp only [A]
    have hsum : ∑ p ∈ R z, X z p ≤ (N : ℝ) * M₀ := by
      calc
        ∑ p ∈ R z, X z p ≤ ∑ _p ∈ R z, M₀ := Finset.sum_le_sum (hX_ub z hz)
        _ = ((R z).card : ℝ) * M₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * M₀ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard z hz) (le_of_lt hM₀)
    rw [one_div, inv_mul_le_iff₀ hN_pos]
    exact hsum
  -- Stage 1: lower bound on `∑_{z ∈ GoodZ} w z`
  have hsplitZ :
      ∑ z ∈ Z, w z * A z =
        (∑ z ∈ GoodZ, w z * A z) +
          ∑ z ∈ Z.filter (fun z => ¬ (3 * c₁ / 4 ≤ A z)), w z * A z :=
    (Finset.sum_filter_add_sum_filter_not Z (fun z => 3 * c₁ / 4 ≤ A z)
      (fun z => w z * A z)).symm
  have hgoodZ_ub : ∑ z ∈ GoodZ, w z * A z ≤ M₀ * ∑ z ∈ GoodZ, w z := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have hzZ : z ∈ Z := (Finset.mem_filter.mp hz).1
    calc
      w z * A z ≤ w z * M₀ := mul_le_mul_of_nonneg_left (hA_ub z hzZ) (hw_nonneg z hzZ)
      _ = M₀ * w z := mul_comm _ _
  have hbadZ_ub :
      ∑ z ∈ Z.filter (fun z => ¬ (3 * c₁ / 4 ≤ A z)), w z * A z ≤ (3 * c₁ / 4) * S := by
    calc
      ∑ z ∈ Z.filter (fun z => ¬ (3 * c₁ / 4 ≤ A z)), w z * A z
        ≤ ∑ z ∈ Z.filter (fun z => ¬ (3 * c₁ / 4 ≤ A z)), w z * (3 * c₁ / 4) := by
          refine Finset.sum_le_sum fun z hz => ?_
          obtain ⟨hzZ, hnot⟩ := Finset.mem_filter.mp hz
          exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hnot)) (hw_nonneg z hzZ)
      _ ≤ ∑ z ∈ Z, w z * (3 * c₁ / 4) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Z) fun z hzZ _ => ?_
          exact mul_nonneg (hw_nonneg z hzZ) (by linarith)
      _ = (3 * c₁ / 4) * S := by
          rw [← Finset.sum_mul, hw_sum, mul_comm]
  have hstage1 : δ * S ≤ ∑ z ∈ GoodZ, w z := by
    have hcomb : c₁ * S ≤ M₀ * (∑ z ∈ GoodZ, w z) + (3 * c₁ / 4) * S := by
      have havg' : c₁ * S ≤ ∑ z ∈ Z, w z * A z := havg
      linarith
    have hquarter : (c₁ / 4) * S ≤ M₀ * ∑ z ∈ GoodZ, w z := by linarith
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 4 * M₀)]
    linarith
  -- Stage 2: for every `z ∈ GoodZ`, lower bound on `#GoodP z`
  refine ⟨hδ_pos, hstage1, ?_⟩
  intro z hz
  obtain ⟨hzZ, hAz⟩ := Finset.mem_filter.mp hz
  have hRz_pos : 0 < (R z).card := by
    by_contra h0
    have hempty : R z = ∅ := Finset.card_eq_zero.mp (by omega)
    have hA0 : A z = 0 := by simp [A, hempty]
    have hAz' : 3 * c₁ / 4 ≤ A z := hAz
    linarith
  let GoodP := (R z).filter (fun p => c₁ / 2 ≤ X z p)
  have hsplitP :
      ∑ p ∈ R z, X z p =
        (∑ p ∈ GoodP, X z p) +
          ∑ p ∈ (R z).filter (fun p => ¬ (c₁ / 2 ≤ X z p)), X z p :=
    (Finset.sum_filter_add_sum_filter_not (R z) (fun p => c₁ / 2 ≤ X z p) (X z)).symm
  have hgoodP_ub : ∑ p ∈ GoodP, X z p ≤ (GoodP.card : ℝ) * M₀ := by
    calc
      ∑ p ∈ GoodP, X z p ≤ ∑ _p ∈ GoodP, M₀ := by
        refine Finset.sum_le_sum fun p hp => hX_ub z hzZ p (Finset.mem_filter.mp hp).1
      _ = (GoodP.card : ℝ) * M₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbadP_ub :
      ∑ p ∈ (R z).filter (fun p => ¬ (c₁ / 2 ≤ X z p)), X z p ≤ (N : ℝ) * (c₁ / 2) := by
    calc
      ∑ p ∈ (R z).filter (fun p => ¬ (c₁ / 2 ≤ X z p)), X z p
        ≤ ∑ _p ∈ (R z).filter (fun p => ¬ (c₁ / 2 ≤ X z p)), (c₁ / 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact le_of_lt (not_le.mp (Finset.mem_filter.mp hp).2)
      _ = (((R z).filter (fun p => ¬ (c₁ / 2 ≤ X z p))).card : ℝ) * (c₁ / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (c₁ / 2) := by
          have hle_card :
              ((R z).filter (fun p => ¬ (c₁ / 2 ≤ X z p))).card ≤ N :=
            le_trans (Finset.card_filter_le _ _) (hcard z hzZ)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle_card) (by linarith)
  have hstage2_N : δ * (N : ℝ) ≤ (GoodP.card : ℝ) := by
    have hAz_N : (3 * c₁ / 4) * (N : ℝ) ≤ ∑ p ∈ R z, X z p := by
      have hAz' : 3 * c₁ / 4 ≤ (1 / (N : ℝ)) * ∑ p ∈ R z, X z p := hAz
      have hmul := mul_le_mul_of_nonneg_right hAz' (le_of_lt hN_pos)
      have hr : ((1 / (N : ℝ)) * ∑ p ∈ R z, X z p) * (N : ℝ) = ∑ p ∈ R z, X z p := by
        field_simp [ne_of_gt hN_pos]
      linarith
    have hquarter_N : (c₁ / 4) * (N : ℝ) ≤ (GoodP.card : ℝ) * M₀ := by linarith
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 4 * M₀)]
    linarith
  have hstage2_R : δ * ((R z).card : ℝ) ≤ (GoodP.card : ℝ) := by
    calc
      δ * ((R z).card : ℝ) ≤ δ * (N : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard z hzZ) (le_of_lt hδ_pos)
      _ ≤ (GoodP.card : ℝ) := hstage2_N
  exact ⟨hRz_pos, hstage2_N, hstage2_R⟩

/-- Clean existential corollary of `double_markov_positive_fraction`. -/
theorem exists_positive_fraction_parents_and_lags {α : Type*} [DecidableEq α]
    (Z : Finset α) (w : α → ℝ) (R : α → Finset ℕ) (X : α → ℕ → ℝ)
    {N : ℕ} (hN : 1 ≤ N) {S c₁ M₀ : ℝ}
    (hw_nonneg : ∀ z ∈ Z, 0 ≤ w z)
    (hw_sum : ∑ z ∈ Z, w z = S)
    (_hS : 0 < S) (hc₁ : 0 < c₁) (hM₀ : 0 < M₀)
    (hcard : ∀ z ∈ Z, (R z).card ≤ N)
    (hX_ub : ∀ z ∈ Z, ∀ p ∈ R z, X z p ≤ M₀)
    (havg : c₁ * S ≤ ∑ z ∈ Z, w z * ((1 / (N : ℝ)) * ∑ p ∈ R z, X z p)) :
    ∃ (δ₁ δ₂ : ℝ) (GoodZ : Finset α),
      0 < δ₁ ∧ 0 < δ₂ ∧ GoodZ ⊆ Z ∧
      δ₁ * S ≤ ∑ z ∈ GoodZ, w z ∧
      ∀ z ∈ GoodZ,
        0 < (R z).card ∧
          δ₂ * ((R z).card : ℝ) ≤ (((R z).filter (fun p => c₁ / 2 ≤ X z p)).card : ℝ) := by
  classical
  have hdm := double_markov_positive_fraction Z w R X hN hw_nonneg hw_sum _hS hc₁ hM₀ hcard hX_ub havg
  refine ⟨c₁ / (4 * M₀), c₁ / (4 * M₀),
    Z.filter (fun z => 3 * c₁ / 4 ≤ (1 / (N : ℝ)) * ∑ p ∈ R z, X z p),
    hdm.1, hdm.1, Finset.filter_subset _ Z, hdm.2.1, fun z hz => ?_⟩
  exact ⟨(hdm.2.2 z hz).1, (hdm.2.2 z hz).2.2⟩

/-! ## Section 4: Pairwise-Independent Walsh-Sign Cancellation & `decide +kernel` Certificate -/

/-- Structural-fuel binary population count helper (terminating immediately on `0` so kernel
evaluation takes `O(log₂ x)` steps without `WellFounded.fix` overhead). -/
def popcountFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n + 1 => ((n + 1) % 2) + popcountFuel fuel ((n + 1) / 2)

/-- Binary population count (`int.bit_count()` in Python's `signed_control`, `W1872` line 266). -/
def popcount (n : ℕ) : ℕ := popcountFuel n n

theorem popcountFuel_zero (fuel : ℕ) : popcountFuel fuel 0 = 0 := by
  cases fuel <;> rfl

theorem popcountFuel_eq_of_le :
    ∀ {f₁ f₂ x : ℕ}, x ≤ f₁ → x ≤ f₂ → popcountFuel f₁ x = popcountFuel f₂ x
  | 0, f₂, x, hx1, _ => by
    have hx0 : x = 0 := Nat.le_zero.mp hx1
    subst hx0
    exact (popcountFuel_zero f₂).symm
  | f₁ + 1, 0, x, _, hx2 => by
    have hx0 : x = 0 := Nat.le_zero.mp hx2
    subst hx0
    rfl
  | f₁ + 1, f₂ + 1, 0, _, _ => rfl
  | f₁ + 1, f₂ + 1, x + 1, hx1, hx2 => by
    simp only [popcountFuel]
    congr 1
    apply popcountFuel_eq_of_le <;> omega

@[simp] theorem popcount_zero : popcount 0 = 0 := rfl

theorem popcount_pos {n : ℕ} (hn : 0 < n) :
    popcount n = (n % 2) + popcount (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold popcount
    dsimp only [popcountFuel]
    congr 1
    apply popcountFuel_eq_of_le <;> omega

@[simp] theorem popcount_two_mul (m : ℕ) : popcount (2 * m) = popcount m := by
  cases m with
  | zero => rfl
  | succ k =>
    rw [popcount_pos (by omega : 0 < 2 * (k + 1))]
    have hmod : (2 * (k + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (k + 1)) / 2 = k + 1 := by omega
    rw [hmod, hdiv, zero_add]

@[simp] theorem popcount_two_mul_add_one (m : ℕ) :
    popcount (2 * m + 1) = popcount m + 1 := by
  rw [popcount_pos (by omega : 0 < 2 * m + 1)]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hmod, hdiv, add_comm]

/-- `popcount n` equals the number of `1`-bits of `n` below bit `k` whenever `n < 2 ^ k`. -/
theorem popcount_eq_sum_testBit (k : ℕ) :
    ∀ {n : ℕ}, n < 2 ^ k →
      popcount n = ∑ i ∈ Finset.range k, (n.testBit i).toNat := by
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | succ k ih =>
    intro n hn
    have hdiv_lt : n / 2 < 2 ^ k := by
      rw [pow_succ'] at hn
      omega
    rw [Finset.sum_range_succ']
    have hbits :
        ∑ x ∈ Finset.range k, (n.testBit (x + 1)).toNat =
          ∑ x ∈ Finset.range k, ((n / 2).testBit x).toNat := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.testBit_succ]
    rw [hbits, ← ih hdiv_lt]
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have heq : n = 2 * (n / 2) := by omega
      have hb0 : n.testBit 0 = false := by simp [Nat.testBit_zero, hmod]
      conv_lhs => rw [heq, popcount_two_mul]
      simp [hb0]
    · have heq : n = 2 * (n / 2) + 1 := by omega
      have hb0 : n.testBit 0 = true := by simp [Nat.testBit_zero, hmod]
      conv_lhs => rw [heq, popcount_two_mul_add_one]
      simp [hb0]

/-- Bitwise AND with an even mask shifts right by one bit: `d &&& (2 * m) = 2 * ((d / 2) &&& m)`. -/
theorem and_two_mul (d m : ℕ) : d &&& (2 * m) = 2 * ((d / 2) &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h1 : (2 * m) / 2 = m := by omega
    have h2 : (2 * ((d / 2) &&& m)) / 2 = (d / 2) &&& m := by omega
    rw [h1, h2, Nat.testBit_and]

/-- Bitwise AND with an odd mask splits into `(d / 2) &&& m` and the lowest bit `d % 2`. -/
theorem and_two_mul_add_one (d m : ℕ) :
    d &&& (2 * m + 1) = 2 * ((d / 2) &&& m) + d % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;>
      simp [Nat.testBit_zero, hd]
  | succ i =>
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * ((d / 2) &&& m) + d % 2) / 2 = (d / 2) &&& m := by omega
    rw [h1, h2, Nat.testBit_and]

/-- Even/odd decomposition of a sum over `Finset.range (2 * M)`. -/
theorem sum_range_two_mul {R : Type*} [AddCommMonoid R] (M : ℕ) (f : ℕ → R) :
    ∑ mask ∈ Finset.range (2 * M), f mask =
      ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h2 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

/-- **General Walsh-Character Orthogonality**:
Whenever `d % 2 ^ k ≠ 0`, summing `(-1 : ℤ) ^ popcount (d &&& mask)` over
`mask ∈ Finset.range (2 ^ k)` equals `0` identically. -/
theorem sum_walsh_eq_zero_of_mod_ne_zero (k : ℕ) :
    ∀ {d : ℕ}, d % 2 ^ k ≠ 0 →
      ∑ mask ∈ Finset.range (2 ^ k), (-1 : ℤ) ^ popcount (d &&& mask) = 0 := by
  induction k with
  | zero =>
    intro d hd
    exact False.elim (hd (Nat.mod_one d))
  | succ k ih =>
    intro d hd
    rw [pow_succ', sum_range_two_mul (2 ^ k)]
    have hfactor :
        ∑ m ∈ Finset.range (2 ^ k),
            ((-1 : ℤ) ^ popcount (d &&& (2 * m)) +
              (-1 : ℤ) ^ popcount (d &&& (2 * m + 1))) =
          (1 + (-1 : ℤ) ^ (d % 2)) *
            ∑ m ∈ Finset.range (2 ^ k), (-1 : ℤ) ^ popcount ((d / 2) &&& m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [and_two_mul, and_two_mul_add_one, popcount_two_mul]
      rcases Nat.mod_two_eq_zero_or_one d with hmod | hmod
      · rw [hmod, add_zero, popcount_two_mul, pow_zero]
        ring
      · rw [hmod, popcount_two_mul_add_one, pow_succ, pow_one]
        ring
    rw [hfactor]
    rcases Nat.mod_two_eq_zero_or_one d with hmod | hmod
    · have hdiv_mod : (d / 2) % 2 ^ k ≠ 0 := by
        intro hzero
        apply hd
        have hd_eq : d = 2 * (d / 2) := by omega
        rw [hd_eq, pow_succ', Nat.mul_mod_mul_left, hzero, mul_zero]
      rw [ih hdiv_mod, mul_zero]
    · rw [hmod]
      norm_num

/-- Distinct naturals have nonzero bitwise XOR: `z ≠ u → z ^^^ u ≠ 0`. -/
theorem xor_ne_zero_of_ne {z u : ℕ} (hne : z ≠ u) : z ^^^ u ≠ 0 := by
  intro hxor
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  have hbit : (z ^^^ u).testBit i = false := by simp [hxor]
  rw [Nat.testBit_xor] at hbit
  revert hbit
  cases z.testBit i <;> cases u.testBit i <;> decide

/-- **Pairwise-Independent Walsh-Sign Cancellation over `ℤ` (`W1872` §5 `signed_control`
lines 266–268)**:
For **every** `k : ℕ` and every distinct pair `z ≠ u` in `Finset.range (2 ^ k)`,
`∑_{mask ∈ range (2^k)} (-1 : ℤ) ^ popcount ((z ^^^ u) &&& mask) = 0`. -/
theorem sum_walsh_pair_int_eq_zero (k : ℕ) {z u : ℕ}
    (hz : z ∈ Finset.range (2 ^ k)) (hu : u ∈ Finset.range (2 ^ k)) (hne : z ≠ u) :
    ∑ mask ∈ Finset.range (2 ^ k), (-1 : ℤ) ^ popcount ((z ^^^ u) &&& mask) = 0 := by
  apply sum_walsh_eq_zero_of_mod_ne_zero k
  have hxor_lt : z ^^^ u < 2 ^ k :=
    Nat.bitwise_lt_two_pow (Finset.mem_range.mp hz) (Finset.mem_range.mp hu)
  rw [Nat.mod_eq_of_lt hxor_lt]
  exact xor_ne_zero_of_ne hne

/-- **Pairwise-Independent Walsh-Sign Cancellation over `ℝ` (`W1872` §5 `signed_control`)**:
For **every** `k : ℕ` and every distinct pair `z ≠ u` in `Finset.range (2 ^ k)`,
`∑_{mask ∈ range (2^k)} (-1 : ℝ) ^ popcount ((z ^^^ u) &&& mask) = 0`. -/
theorem sum_walsh_pair_real_eq_zero (k : ℕ) {z u : ℕ}
    (hz : z ∈ Finset.range (2 ^ k)) (hu : u ∈ Finset.range (2 ^ k)) (hne : z ≠ u) :
    ∑ mask ∈ Finset.range (2 ^ k), (-1 : ℝ) ^ popcount ((z ^^^ u) &&& mask) = 0 := by
  have hint := sum_walsh_pair_int_eq_zero k hz hu hne
  have hcast : (↑(∑ mask ∈ Finset.range (2 ^ k), (-1 : ℤ) ^ popcount ((z ^^^ u) &&& mask)) : ℝ) = 0 := by
    rw [hint, Int.cast_zero]
  simpa using hcast

/-- Single-parent Walsh sign `σ_mask(z) = (-1) ^ popcount (z &&& mask)`. -/
def walshSignReal (mask z : ℕ) : ℝ := (-1 : ℝ) ^ popcount (z &&& mask)

/-- Factoring the pair Walsh sign into single-parent Walsh signs:
`walshSignReal mask z * walshSignReal mask u = (-1) ^ popcount ((z ^^^ u) &&& mask)`. -/
theorem walshSignReal_mul_eq (mask : ℕ) :
    ∀ z u : ℕ,
      walshSignReal mask z * walshSignReal mask u =
        (-1 : ℝ) ^ popcount ((z ^^^ u) &&& mask) := by
  unfold walshSignReal
  induction mask using Nat.strong_induction_on with
  | h mask ih =>
    intro z u
    by_cases hm0 : mask = 0
    · subst hm0
      simp
    · rcases Nat.mod_two_eq_zero_or_one mask with hmod | hmod
      · have hmask : mask = 2 * (mask / 2) := by omega
        have hlt : mask / 2 < mask := by omega
        have hxor_div : (z ^^^ u) / 2 = (z / 2) ^^^ (u / 2) := by
          apply Nat.eq_of_testBit_eq
          intro i
          simp [← Nat.testBit_succ]
        conv_lhs => rw [hmask]
        conv_rhs => rw [hmask]
        rw [and_two_mul, and_two_mul, and_two_mul,
          popcount_two_mul, popcount_two_mul, popcount_two_mul, hxor_div]
        exact ih (mask / 2) hlt (z / 2) (u / 2)
      · have hmask : mask = 2 * (mask / 2) + 1 := by omega
        have hlt : mask / 2 < mask := by omega
        have hxor_div : (z ^^^ u) / 2 = (z / 2) ^^^ (u / 2) := by
          apply Nat.eq_of_testBit_eq
          intro i
          simp [← Nat.testBit_succ]
        have hxor_mod :
            (-1 : ℝ) ^ (z % 2) * (-1 : ℝ) ^ (u % 2) = (-1 : ℝ) ^ ((z ^^^ u) % 2) := by
          have ht := Nat.testBit_xor z u 0
          simp only [Nat.testBit_zero] at ht
          rcases Nat.mod_two_eq_zero_or_one z with hz2 | hz2 <;>
            rcases Nat.mod_two_eq_zero_or_one u with hu2 | hu2 <;>
            rcases Nat.mod_two_eq_zero_or_one (z ^^^ u) with hzu2 | hzu2 <;>
            (simp [hz2, hu2, hzu2] at ht ⊢; try norm_num)
        have hpop_mod : ∀ a q : ℕ, (-1 : ℝ) ^ popcount (2 * q + a % 2) =
            (-1 : ℝ) ^ popcount q * (-1 : ℝ) ^ (a % 2) := by
          intro a q
          rcases Nat.mod_two_eq_zero_or_one a with ha | ha
          · rw [ha, add_zero, popcount_two_mul, pow_zero, mul_one]
          · rw [ha, popcount_two_mul_add_one, pow_add]
        conv_lhs => rw [hmask]
        conv_rhs => rw [hmask]
        rw [and_two_mul_add_one, and_two_mul_add_one, and_two_mul_add_one,
          hpop_mod z, hpop_mod u, hpop_mod (z ^^^ u), hxor_div]
        calc
          ((-1 : ℝ) ^ popcount ((z / 2) &&& (mask / 2)) * (-1 : ℝ) ^ (z % 2)) *
              ((-1 : ℝ) ^ popcount ((u / 2) &&& (mask / 2)) * (-1 : ℝ) ^ (u % 2))
            = ((-1 : ℝ) ^ popcount ((z / 2) &&& (mask / 2)) *
                (-1 : ℝ) ^ popcount ((u / 2) &&& (mask / 2))) *
                ((-1 : ℝ) ^ (z % 2) * (-1 : ℝ) ^ (u % 2)) := by ring
          _ = (-1 : ℝ) ^ popcount (((z / 2) ^^^ (u / 2)) &&& (mask / 2)) *
                (-1 : ℝ) ^ ((z ^^^ u) % 2) := by
              rw [ih (mask / 2) hlt (z / 2) (u / 2), hxor_mod]

/-- Strict separation `z < u` on separated powers of four thirds (`W1872` §5 lines 153 & 262):
whenever `1 ≤ p`, `1 ≤ z`, and `⌈(4 / 3)^p * z⌉ ≤ (u : ℤ)`, we have `z < u`. -/
theorem lt_of_ceil_fourThirds_pow_le {p z u : ℕ} (hp : 1 ≤ p) (hz : 1 ≤ z)
    (hu : ⌈((4 / 3 : ℝ) ^ p) * (z : ℝ)⌉ ≤ (u : ℤ)) :
    z < u := by
  have hpow : (4 / 3 : ℝ) ≤ (4 / 3 : ℝ) ^ p := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [pow_add, pow_one]
    have hq : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hstrict : (z : ℝ) < ((4 / 3 : ℝ) ^ p) * (z : ℝ) := by
    nlinarith
  have hle_u : ((4 / 3 : ℝ) ^ p) * (z : ℝ) ≤ (u : ℝ) := by
    have h1 : ((4 / 3 : ℝ) ^ p) * (z : ℝ) ≤ (⌈((4 / 3 : ℝ) ^ p) * (z : ℝ)⌉ : ℝ) :=
      Int.le_ceil _
    have h2 : (⌈((4 / 3 : ℝ) ^ p) * (z : ℝ)⌉ : ℝ) ≤ ((u : ℤ) : ℝ) := by exact_mod_cast hu
    simpa using le_trans h1 h2
  exact_mod_cast lt_of_lt_of_le hstrict hle_u

/-- Explicit specialization of `lt_of_ceil_fourThirds_pow_le` to `signed_control`'s range
`2 ≤ p` and `16 ≤ z` (`W1872` lines 256–262). -/
theorem lt_of_ceil_fourThirds_pow_le_of_ge_16 {p z u : ℕ} (hp : 2 ≤ p) (hz : 16 ≤ z)
    (hu : ⌈((4 / 3 : ℝ) ^ p) * (z : ℝ)⌉ ≤ (u : ℤ)) :
    z < u :=
  lt_of_ceil_fourThirds_pow_le (by omega) (by omega) hu

/-- **Walsh-Sign Control Theorem for Separated Pair Families (`W1872` §5 lines 153 & 253–270)**:
For any finite family `pairs : Finset (ℕ × ℕ)` of separated pairs `z < u < 2 ^ k` with
unsigned pair weights `W : ℕ × ℕ → ℝ`:
1. All-equal signs (`σ ≡ 1` and `σ ≡ -1`) attain the full aligned sum `C_abs = ∑_{x ∈ pairs} W x`;
2. Averaging the signed sum over the `2 ^ k` pairwise-independent Walsh sign assignments
   `walshSignReal mask` (or equivalently `(-1) ^ popcount ((z ^^^ u) &&& mask)`) yields `0`
   identically. -/
theorem walsh_sign_control_family (k : ℕ) (pairs : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℝ)
    (hsep : ∀ x ∈ pairs, x.1 < x.2 ∧ x.2 < 2 ^ k) :
    (∑ x ∈ pairs, (1 : ℝ) * (1 : ℝ) * W x = ∑ x ∈ pairs, W x) ∧
      (∑ x ∈ pairs, (-1 : ℝ) * (-1 : ℝ) * W x = ∑ x ∈ pairs, W x) ∧
      (∑ mask ∈ Finset.range (2 ^ k),
          ∑ x ∈ pairs, (-1 : ℝ) ^ popcount ((x.1 ^^^ x.2) &&& mask) * W x = 0) ∧
      ((1 / (2 ^ k : ℝ)) *
          ∑ mask ∈ Finset.range (2 ^ k),
            ∑ x ∈ pairs, walshSignReal mask x.1 * walshSignReal mask x.2 * W x = 0) := by
  have hall_one : ∑ x ∈ pairs, (1 : ℝ) * (1 : ℝ) * W x = ∑ x ∈ pairs, W x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hall_neg_one : ∑ x ∈ pairs, (-1 : ℝ) * (-1 : ℝ) * W x = ∑ x ∈ pairs, W x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hwalsh_zero :
      ∑ mask ∈ Finset.range (2 ^ k),
        ∑ x ∈ pairs, (-1 : ℝ) ^ popcount ((x.1 ^^^ x.2) &&& mask) * W x = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [← Finset.sum_mul]
    obtain ⟨hlt, hu_lt⟩ := hsep x hx
    have hz_mem : x.1 ∈ Finset.range (2 ^ k) := Finset.mem_range.mpr (lt_trans hlt hu_lt)
    have hu_mem : x.2 ∈ Finset.range (2 ^ k) := Finset.mem_range.mpr hu_lt
    rw [sum_walsh_pair_real_eq_zero k hz_mem hu_mem (ne_of_lt hlt), zero_mul]
  have hmean_zero :
      (1 / (2 ^ k : ℝ)) *
        ∑ mask ∈ Finset.range (2 ^ k),
          ∑ x ∈ pairs, walshSignReal mask x.1 * walshSignReal mask x.2 * W x = 0 := by
    have heq :
        (∑ mask ∈ Finset.range (2 ^ k),
          ∑ x ∈ pairs, walshSignReal mask x.1 * walshSignReal mask x.2 * W x) =
        ∑ mask ∈ Finset.range (2 ^ k),
          ∑ x ∈ pairs, (-1 : ℝ) ^ popcount ((x.1 ^^^ x.2) &&& mask) * W x := by
      refine Finset.sum_congr rfl fun mask _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [walshSignReal_mul_eq]
    rw [heq, hwalsh_zero, mul_zero]
  exact ⟨hall_one, hall_neg_one, hwalsh_zero, hmean_zero⟩

/-! ### Executable `decide +kernel` Sanity Certificate for `W1872` -/

/-- Structural-fuel arrival counter for `T₁` into `{1, 2}` for executable kernel checks. -/
def arrivalFuel : ℕ → ℕ → Option ℕ
  | 0, x => if x = 1 ∨ x = 2 then some 0 else none
  | fuel + 1, x =>
    if x = 1 ∨ x = 2 then some 0
    else match arrivalFuel fuel (T₁ x) with
      | some k => some (1 + k)
      | none => none

/-- Exact soundness of `arrivalFuel`: `arrivalFuel fuel x = some k` certifies `tau12 x = k`. -/
theorem tau12_eq_of_arrivalFuel_eq_some :
    ∀ {fuel x k : ℕ}, arrivalFuel fuel x = some k → tau12 x = (k : ℕ∞)
  | 0, x, k, h => by
    dsimp only [arrivalFuel] at h
    split_ifs at h with hx
    cases h
    simpa using tau12_eq_zero_of_mem hx
  | fuel + 1, x, k, h => by
    dsimp only [arrivalFuel] at h
    split_ifs at h with hx
    · cases h
      simpa using tau12_eq_zero_of_mem hx
    · cases hrec : arrivalFuel fuel (T₁ x) with
      | none => simp [hrec] at h
      | some m =>
        simp only [hrec, Option.some.injEq] at h
        subst h
        have hx_ne0 : x ≠ 0 := by
          rintro rfl
          have htau0 : tau12 0 = (m : ℕ∞) := by
            simpa [T₁] using tau12_eq_of_arrivalFuel_eq_some hrec
          rw [tau12_zero] at htau0
          exact ENat.top_ne_natCast m htau0
        have hx_gt2 : 2 < x := by omega
        rw [tau12_step_of_gt_two hx_gt2, tau12_eq_of_arrivalFuel_eq_some hrec]
        rfl

/-- Executable rational window score (`score(x, w, v)` in `check_separated_siblings.py` line 174)
using 120 steps of fuel (sufficient for all `x < 260`, max shortcut arrival `≤ 80`). -/
def execScoreQ (x w v : ℕ) : ℚ :=
  let arr := (arrivalFuel 120 x).getD 0
  ((min (v - w + 1) (arr - w) : ℕ) : ℚ) / ((v - w + 1 : ℕ) : ℚ)

def execSiblingsQ (z w v : ℕ) : ℚ :=
  execScoreQ (2 * z + 1) (w + 1) (v + 1) - execScoreQ (2 * z) (w + 1) (v + 1)

/-- Executable check of `W1872` `test_dates` identities (clock identity, sign uniformity,
and early-merger vanishing) on `[4, 64)` for window `(w, v) = (12, 33)`. -/
def checkDatesWindow (lo hi w v : ℕ) : Bool :=
  (List.range' lo (hi - lo)).all fun z =>
    match arrivalFuel 120 (2 * z + 1), arrivalFuel 120 (2 * z),
          arrivalFuel 120 (3 * z + 2), arrivalFuel 120 z with
    | some aOdd, some aEven, some _, some _ =>
      let d := execSiblingsQ z w v
      let clockOk := decide (d = execScoreQ (3 * z + 2) w v - execScoreQ z w v)
      let absSum : ℕ :=
        ((List.range' w (v - w + 1)).map fun t =>
          Int.natAbs ((if t + 1 < aOdd then (1 : ℤ) else 0) -
            (if t + 1 < aEven then (1 : ℤ) else 0))).sum
      let signOk := decide (|d| = (absSum : ℚ) / ((v - w + 1 : ℕ) : ℚ))
      let mergeOk :=
        ((List.range' 1 4).all fun t =>
          if 2 ^ (t + 1) ≤ z ∧ T₁^[t] z = T₁^[t] (3 * z + 2) then decide (d = 0) else true)
      clockOk && signOk && mergeOk
    | _, _, _, _ => false

/-- Executable 128-mask (`2^7 = 128`) Walsh sign-control check matching `signed_control()`
in `W1872` lines 253–270 on concrete `(4 / 3)^2` separated pairs in `[16, 48) × [16, 128)`. -/
def checkSignedControl128 : Bool :=
  let pairs : List (ℕ × ℕ × ℚ) :=
    ((List.range' 16 32).flatMap fun z =>
      let uLo := (16 * z + 8) / 9   -- `⌈(4/3)^2 * z⌉`
      let uHi := min 128 ((16 * (z + 1) + 8) / 9)
      (List.range' uLo (uHi - uLo)).map fun u =>
        (z, u, |execSiblingsQ z 12 33| * |execSiblingsQ u 12 33| / (z : ℚ)))
  let allSep := pairs.all fun ⟨z, u, _⟩ => decide (z < u ∧ u < 128)
  let alignedPos := decide ((0 : ℚ) < (pairs.map fun ⟨_, _, w⟩ => w).sum)
  let walshZero :=
    decide ((((List.range 128).map fun mask =>
      (pairs.map fun ⟨z, u, w⟩ =>
        ((-1 : ℚ) ^ popcount ((z ^^^ u) &&& mask)) * w).sum).sum) = 0)
  allSep && alignedPos && walshZero

/-- **Executable `decide +kernel` Certificate for `W1872`**:
1. All `z ∈ [4, 64)` hit `{1, 2}` within 120 shortcut steps and satisfy the exact two-date
   sibling-parent identity, deadline sign uniformity, and early-merger vanishing on `(12, 33)`
   and `(17, 30)`;
2. Explicit early-merger witness `z = 14` (`3z + 2 = 44`) merges at `T₁^[2] 14 = 11 = T₁^[2] 44`
   with `execSiblingsQ 14 12 33 = 0`, while non-merging `z = 16` has `execSiblingsQ 16 12 33 ≠ 0`;
3. Over `2^7 = 128` pairwise-independent Walsh sign patterns on `(4 / 3)^2`-separated pairs in
   `[16, 128)`, the aligned sum is strictly positive while the 128-mask Walsh sum vanishes
   identically (`0 : ℚ`). -/
theorem w1872_kernel_certificate :
    checkDatesWindow 4 64 12 33 = true ∧
      checkDatesWindow 4 64 17 30 = true ∧
      T₁^[2] 14 = 11 ∧
      T₁^[2] (3 * 14 + 2) = 11 ∧
      execSiblingsQ 14 12 33 = 0 ∧
      execSiblingsQ 16 12 33 ≠ 0 ∧
      checkSignedControl128 = true := by
  decide +kernel

end SeparatedFourThirds
end Collatz
