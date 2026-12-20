import Collatz.Escape.Diagonal
import Collatz.Escape.Trace

/-!
# Comparing equal-time classes and whole components

The full sum keeps different time offsets of an escaping path. The filtered
limit keeps just one entry for its entire component. The offset bound pays
at least four times that entry, even if there are infinitely many components.
-/

noncomputable section
namespace Collatz.Escape
open Finset Filter Cycles
open scoped Classical

/-- Ordinary minima normalized by x+1, as in the offset estimate. -/
def rootMass (x : ℕ) : ℝ := if rootStart x then 1 / ((x:ℝ)+1) else 0

theorem rootMass_nonneg (x : ℕ) : 0 ≤ rootMass x := by
  unfold rootMass
  split <;> positivity

private theorem root_partial (s : Finset ℕ) :
    4 * (∑ x ∈ s, rootMass x) ≤ ∑' z, atom z := by
  unfold rootMass
  rw [← sum_filter, mul_sum]
  simp only [mul_one_div]
  apply components_lower
  · intro x hx
    have h := (mem_filter.mp hx).2
    exact ⟨h.1,h.2.1⟩
  · intro x hx y hy ne h
    exact ne (root_unique (mem_filter.mp hx).2 (mem_filter.mp hy).2 h)

theorem rootMass_summable : Summable rootMass := by
  apply summable_of_sum_le rootMass_nonneg (c := (∑' z, atom z)/4)
  intro s
  linarith [root_partial s]

theorem rootMass_bound : 4 * (∑' x, rootMass x) ≤ ∑' z, atom z :=
  le_of_tendsto (rootMass_summable.hasSum.const_mul 4) (Eventually.of_forall root_partial)

/-- The filtered mass is at most the sum of 1/(a+1) over ordinary minima a. -/
theorem bestScore_root : (∑' x, bestScore x) ≤ ∑' x, rootMass x := by
  apply bestScore_summable.tsum_le_of_sum_le
  intro s
  let t := s.filter (fun x => 0 < x ∧ ∀ n, competes x n)
  have pos (x : ℕ) (hx : x ∈ t) : 0 < x := (mem_filter.mp hx).2.1
  have sel (x : ℕ) (hx : x ∈ t) : ∀ n, competes x n := (mem_filter.mp hx).2.2
  have esc (x : ℕ) (hx : x ∈ t) : ¬BoundedPath x :=
    unbounded_of_fast (pos x hx) fun n hn => competes_fast (pos x hx) (sel x hx n) hn
  choose! a ha using fun x (hx : x ∈ t) => root_exists (pos x hx) (esc x hx)
  have inj : Set.InjOn a ↑t := by
    intro x hx y hy e
    have he := (ha x hx).2.1
    rw [e] at he
    exact best_unique (pos x hx) (pos y hy) (sel x hx) (sel y hy)
      (common_component he (ha y hy).2.1)
  unfold bestScore
  rw [← sum_filter]
  calc
    _ ≤ ∑ x ∈ t, rootMass (a x) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨le,_,hr⟩ := ha x hx
      rw [rootMass, if_pos hr]
      refine le_trans ?_ (one_div_le_one_div_of_le (by positivity)
        (show (a x:ℝ)+1 ≤ (x:ℝ)+1 by gcongr))
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact height_gain (pos x hx) (esc x hx)
    _ = ∑ y ∈ t.image a, rootMass y := (sum_image inj).symm
    _ ≤ _ := rootMass_summable.sum_le_tsum _ (fun _ _ => rootMass_nonneg _)

/-- Comparing across dates reduces the limiting mass by at least a factor of four. -/
theorem four_best_le : 4 * (∑' x, bestScore x) ≤ ∑' z, atom z :=
  (mul_le_mul_of_nonneg_left bestScore_root (by norm_num : (0:ℝ) ≤ 4)).trans rootMass_bound

end Collatz.Escape
