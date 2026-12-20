import Collatz.Escape.Witness

/-!
# A lower bound on the score before any repetition or descent

Among distinct integers above a floor x the largest of k+1 inputs is at
least x+k. Its correction is at most log(1+1/(3x+k)). Removing it and
iterating gives a telescoping bound with no assumption on the endpoint.
-/

namespace Collatz.Escape
open Cycles Finset Real

private noncomputable def stepCost (y : ℕ) : ℝ :=
  if y % 2 = 1 then log (1 + 1 / (3 * (y:ℝ))) else 0

private theorem sum_stepCost {x : ℕ} (hx : 0 < x) (s : Finset ℕ)
    (hs : ∀ y ∈ s, x ≤ y) :
    ∑ y ∈ s, stepCost y ≤ log (3 * (x:ℝ) + s.card) - log (3 * (x:ℝ)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp
    let y := s.max' hn
    have hy : y ∈ s := s.max'_mem hn
    let r := s.erase y
    have hr : r.card + 1 = s.card := card_erase_add_one hy
    have hxy : x + r.card ≤ y := by
      have hsub : s ⊆ Icc x y := fun z hz => mem_Icc.mpr ⟨hs z hz, s.le_max' z hz⟩
      have hcard := card_le_card hsub
      rw [Nat.card_Icc] at hcard
      omega
    have hp : (0:ℝ) < 3 * (x:ℝ) + r.card := by positivity
    have hstep : stepCost y ≤ log (1 + 1 / (3 * (x:ℝ) + r.card)) := by
      unfold stepCost
      split
      · have y0 : 0 < y := hx.trans_le (hs y hy)
        apply log_le_log (by positivity)
        apply add_le_add_right
        exact one_div_le_one_div_of_le hp
          (by exact_mod_cast (show 3*x + r.card ≤ 3*y by omega))
      · exact log_nonneg (le_add_of_nonneg_right (by positivity))
    have hsum := ih r (erase_ssubset hy) (fun z hz => hs z (erase_subset _ _ hz))
    rw [show 1 + 1 / (3 * (x:ℝ) + r.card) =
        (3 * (x:ℝ) + r.card + 1) / (3 * (x:ℝ) + r.card) by field_simp,
      log_div (by positivity) hp.ne'] at hstep
    rw [← sum_erase_add s stepCost hy, ← hr, Nat.cast_add, Nat.cast_one, ← add_assoc]
    change (∑ z ∈ r, stepCost z) + stepCost y ≤ _
    linarith

/-- Distinct inputs above the starting floor bound the accumulated correction. -/
theorem fresh_corr {x n : ℕ} (hx : 0 < x)
    (hf : Set.InjOn (fun i : ℕ => T₁^[i] x) ↑(Finset.range n))
    (ha : ∀ i < n, x ≤ T₁^[i] x) :
    corr x n ≤ log (3 * (x:ℝ) + n) - log (3 * (x:ℝ)) := by
  have h := sum_stepCost hx ((range n).image (fun i => T₁^[i] x)) (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact ha i (mem_range.mp hi))
  rw [sum_image hf, card_image_of_injOn hf, card_range] at h
  exact h

/-- The score on a fresh segment is at least the reciprocal of x+n/3. -/
theorem fresh_score_three {x n : ℕ} (hx : 0 < x)
    (hf : Set.InjOn (fun i : ℕ => T₁^[i] x) ↑(Finset.range n))
    (ha : ∀ i < n, x ≤ T₁^[i] x) :
    3 / (3 * (x:ℝ) + n) ≤ score x n := by
  have h := exp_le_exp.mpr (neg_le_neg (fresh_corr hx hf ha))
  rw [neg_sub, exp_sub, exp_log (by positivity), exp_log (by positivity)] at h
  rw [score, le_div_iff₀ (by positivity), div_mul_eq_mul_div]
  exact h

/-- A coarser integer-denominator version of the score bound. -/
theorem fresh_score {x n : ℕ} (hx : 0 < x)
    (hf : Set.InjOn (fun i : ℕ => T₁^[i] x) ↑(Finset.range n))
    (ha : ∀ i < n, x ≤ T₁^[i] x) :
    1 / ((x:ℝ) + n) ≤ score x n := by
  refine le_trans ?_ (fresh_score_three hx hf ha)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

end Collatz.Escape
