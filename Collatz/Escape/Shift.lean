import Collatz.Escape.Atoms

/-!
# Shifting the limiting score along a path

Removing a prefix divides the limiting score by that prefix's slope.
On an unbounded path the remaining correction tends to one.
-/

namespace Collatz.Escape
open Cycles Finset Filter
open scoped Topology

private theorem split_score {x : ℕ} (hx : 0 < x) (n m : ℕ) :
    score x (m+n) = (3:ℝ)^(oddCount x n) / 2^n * score (T₁^[n] x) m := by
  have ho : oddCount x (m+n) = oddCount x n + oddCount (T₁^[n] x) m := by
    rw [Nat.add_comm m n]
    unfold oddCount
    rw [sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.add_comm n i, Function.iterate_add_apply]
  rw [score_eq hx, score_eq (iterate_T₁_pos hx n), ho, Function.iterate_add_apply,
    pow_add, pow_add, div_mul_div_comm]
  congr 1
  ring

/-- Factoring off any finite prefix multiplies the remaining score by its slope. -/
theorem score_shift_iterate {x : ℕ} (hx : 0 < x) (n : ℕ) :
    limitScore x = (3:ℝ)^(oddCount x n) / 2^n * limitScore (T₁^[n] x) := by
  apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat n).mpr (score_limit x))
  exact ((score_limit (T₁^[n] x)).const_mul _).congr'
    (Eventually.of_forall fun m => (split_score hx n m).symm)

/-- One inverse slope factor for a single step, valid also on bounded paths. -/
theorem score_shift {x : ℕ} (hx : 0 < x) :
    limitScore (T₁ x) = (if x % 2 = 1 then (2/3:ℝ) else 2) * limitScore x := by
  rw [score_shift_iterate hx 1]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
    simp [oddCount, h]
  ring

/-- Along an unbounded path, the limiting score approaches the reciprocal
of the current state with relative error tending to zero. -/
theorem shift_limit {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    Tendsto (fun n : ℕ => (T₁^[n] x : ℝ) * limitScore (T₁^[n] x)) atTop (𝓝 1) := by
  have hp := ((limitScore_pos hx).mpr hu).ne'
  have ht : Tendsto (fun n => limitScore x / score x n) atTop (𝓝 1) := by
    rw [← div_self hp]
    exact tendsto_const_nhds.div (score_limit x) hp
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hy : (0:ℝ) < T₁^[n] x := by exact_mod_cast iterate_T₁_pos hx n
  rw [score_shift_iterate hx n, score_eq hx n]
  field_simp

end Collatz.Escape
