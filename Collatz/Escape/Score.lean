import Collatz.Cycles
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Weights of single shortcut paths

The reciprocal corrected height is the rational multiplier divided by
the destination. On a bounded orbit the odd-step correction tends to
infinity, so the weight tends to zero, including on nontrivial cycles. -/

namespace Collatz.Escape
open Cycles Filter Finset Real
open scoped Topology

/-- An orbit contained in a fixed finite interval under the shortcut. -/
def BoundedPath (x : ℕ) : Prop := ∃ B : ℕ, ∀ k : ℕ, T₁^[k] x ≤ B

theorem bounded_iff : NoDivergentOrbits ↔ ∀ x : ℕ, 0 < x → BoundedPath x := by
  constructor
  · intro h x hx
    obtain ⟨B, hB⟩ := h x hx
    refine ⟨B, fun k => ?_⟩
    obtain ⟨j, _, hj⟩ := exists_iterate_T_eq_iterate_T₁ k x
    exact hj ▸ hB j
  · intro h x hx
    obtain ⟨B, hB⟩ := h x hx
    refine ⟨2*B, fun k => ?_⟩
    have step : ∃ j, T^[k] x = T₁^[j] x ∨ T^[k] x = 2 * T₁^[j] x := by
      induction k with
      | zero => exact ⟨0, Or.inl rfl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨j, hj | hj⟩ := ih
        · refine ⟨j+1, ?_⟩
          rw [hj, Function.iterate_succ_apply', T, T₁]
          split <;> omega
        · exact ⟨j, Or.inl (by rw [hj,T]; split <;> omega)⟩
    obtain ⟨j, hj⟩ := step
    have := hB j
    omega

theorem path_inj {x : ℕ} (hu : ¬ BoundedPath x) :
    Function.Injective (fun i : ℕ => T₁^[i] x) := by
  suffices h : ∀ i j : ℕ, i < j → T₁^[i] x = T₁^[j] x → False by
    intro i j he
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (h i j lt he).elim
    · exact eq
    · exact (h j i gt he.symm).elim
  intro i j lt he
  apply hu
  refine ⟨(range j).sup (fun k => T₁^[k] x), ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < j
    · exact le_sup (f := fun t => T₁^[t] x) (mem_range.mpr hk)
    have same : T₁^[k-j+i] x = T₁^[k] x := by
      rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (by omega : j ≤ k)]
    exact same ▸ ih (k-j+i) (by omega)

theorem upper_endpoint (x n : ℕ) : T₁^[n] x ≤ 2^n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, T₁]
    split <;> omega

theorem lower_endpoint (x n : ℕ) : x ≤ 2^n * T₁^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (by rw [T₁]; split <;> omega))

theorem eventually_in_box (x : ℕ) : ∀ᶠ n : ℕ in atTop, T₁^[n] x ≤ 3^n := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < (3/2:ℝ) by norm_num)).eventually (eventually_ge_atTop (x:ℝ))] with n hn
  apply (upper_endpoint x n).trans
  change (x:ℝ) ≤ (3/2:ℝ)^n at hn
  rw [div_pow, le_div_iff₀ (by positivity), mul_comm] at hn
  exact_mod_cast hn

/-- Weight of a path through time n. All applications use positive starts. -/
noncomputable def score (x n : ℕ) : ℝ := exp (-corr x n) / x

theorem score_eq {x : ℕ} (hx : 0 < x) (n : ℕ) :
    score x n = (3:ℝ)^(oddCount x n) / (2^n * (T₁^[n] x : ℝ)) := by
  have hy := iterate_T₁_pos hx n
  unfold score
  apply Real.log_injOn_pos
  · exact Set.mem_Ioi.mpr (by positivity)
  · exact Set.mem_Ioi.mpr (by positivity)
  rw [log_div (by positivity) (by positivity), log_exp,
      log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_iterate_T₁ hx n]
  ring

theorem score_nonneg (x n : ℕ) : 0 ≤ score x n := by unfold score; positivity

theorem score_anti (x : ℕ) : Antitone (score x) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold score
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [exp_le_exp, neg_le_neg_iff, corr_succ]
  refine le_add_of_nonneg_right ?_
  split
  · exact log_nonneg (le_add_of_nonneg_right (by positivity))
  · exact le_rfl

theorem score_bound (x n : ℕ) : score x n ≤ 1 / (x:ℝ) := by
  simpa [score, corr] using score_anti x (Nat.zero_le n)

/-- The constant in the odd-step correction may depend on the orbit bound. -/
theorem score_zero_of_bounded {x : ℕ} (hx : 0 < x) (h : BoundedPath x) :
    Tendsto (score x) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := h
  have bp : 0 < B := lt_of_lt_of_le hx (hB 0)
  let d := log (1 + 1 / (3 * (B:ℝ)))
  have dp : 0 < d := log_pos (lt_add_of_pos_right _ (by positivity))
  have hd (n : ℕ) : (oddCount x n : ℝ) * d ≤ corr x n := by
    induction n with
    | zero => simp [oddCount, corr]
    | succ n ih =>
      rw [oddCount_succ, corr_succ, Nat.cast_add, add_mul]
      apply add_le_add ih
      rcases Nat.mod_two_eq_zero_or_one (T₁^[n] x) with e | e
      · simp [e]
      simp only [e, if_true, Nat.cast_one, one_mul]
      have yp := iterate_T₁_pos hx n
      apply Real.log_le_log (by positivity)
      apply add_le_add_right
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB n) (by norm_num)
  have ht : Tendsto (corr x) atTop atTop := by
    refine tendsto_atTop.2 (fun a => ?_)
    have l2 := log_pos (show (1:ℝ) < 2 by norm_num)
    have l3 := log_pos (show (1:ℝ) < 3 by norm_num)
    have big : Tendsto (fun n : ℕ => (n:ℝ) * log 2 * d) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const l2).atTop_mul_const dp
    filter_upwards [big.eventually (eventually_ge_atTop
        (log x * d + a * (log 3 + d)))] with n hn
    have hy : 1 ≤ (T₁^[n] x : ℝ) := by exact_mod_cast iterate_T₁_pos hx n
    have hh := log_nonneg hy
    rw [log_iterate_T₁ hx] at hh
    apply le_of_mul_le_mul_right _ (show 0 < log 3 + d by positivity)
    change log x * d + a * (log 3 + d) ≤ (n:ℝ) * log 2 * d at hn
    linarith [mul_nonneg hh dp.le, mul_le_mul_of_nonneg_right (hd n) l3.le]
  unfold score
  simpa [Function.comp_def] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).div_const (x:ℝ)

end Collatz.Escape
