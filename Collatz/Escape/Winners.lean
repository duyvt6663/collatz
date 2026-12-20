import Collatz.Escape.Rows

/-!
# Canonical winners in the inverse row

Break ties at a fixed date and destination by the least positive start.
Once two paths merge, their scores acquire identical positive factors.
Consequently a start that loses once can never be the winner again.
-/

namespace Collatz.Escape
open Cycles Real

/-- The least among all starts of maximal score in the same date-n fiber as x. -/
def canon (x n : ℕ) : Prop :=
  ∀ z : ℕ, 0 < z → T₁^[n] z = T₁^[n] x →
    score z n < score x n ∨ (score z n = score x n ∧ x ≤ z)

private noncomputable def factor (y : ℕ) : ℝ :=
  exp (-(if y % 2 = 1 then log (1 + 1 / (3 * (y:ℝ))) else 0))

private theorem score_step (x n : ℕ) :
    score x (n+1) = score x n * factor (T₁^[n] x) := by
  unfold score factor
  rw [corr_succ, neg_add, exp_add]
  ring

/-- A winner at a later date was already a winner at every earlier date. -/
theorem canon_anti {x n m : ℕ} (h : n ≤ m) (hc : canon x m) : canon x n := by
  induction m, h using Nat.le_induction with
  | base => exact hc
  | succ k _ ih =>
    apply ih
    intro z hz he
    have h' := hc z hz (by simp only [Function.iterate_succ_apply', he])
    have hp : 0 < factor (T₁^[k] x) := exp_pos _
    rw [score_step, score_step, he, mul_lt_mul_iff_left₀ hp] at h'
    exact h'.imp_right fun ⟨e, le⟩ => ⟨mul_right_cancel₀ hp.ne' e, le⟩

/-- Distinct canonical starts have distinct destinations. -/
theorem unique_canon {x y n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (cx : canon x n) (cy : canon y n) (he : T₁^[n] x = T₁^[n] y) : x = y := by
  rcases cx y hy he.symm with h | ⟨h, le⟩
  · rcases cy x hx he with k | ⟨k, _⟩
    · exact (lt_asymm h k).elim
    · exact (h.ne k.symm).elim
  · rcases cy x hx he with k | ⟨_, ge⟩
    · exact (k.ne h.symm).elim
    · exact le_antisymm le ge

/-- Every destination in the row has a canonical positive maximizing start. -/
theorem canon_exists {y n : ℕ} (hy : y ∈ targets n) :
    ∃ x : ℕ, 0 < x ∧ T₁^[n] x = y ∧ canon x n ∧ V n y = score x n := by
  classical
  have candidates : ∃ x : ℕ, 0 < x ∧ T₁^[n] x = y ∧ V n y = score x n := by
    obtain ⟨x,hx,he,hv⟩ := (V_spec hy).1
    exact ⟨x,hx,he,by rw [score_eq hx, he, hv]⟩
  obtain ⟨hx, he, hv⟩ := Nat.find_spec candidates
  refine ⟨Nat.find candidates, hx, he, ?_, hv⟩
  intro z hz h
  have hz' : T₁^[n] z = y := h.trans he
  have hle := le_V hz (show T₁^[n] z ∈ targets n by rw [hz']; exact hy)
  rw [hz',hv] at hle
  rcases hle.lt_or_eq with lt | eq
  · exact Or.inl lt
  · exact Or.inr ⟨eq,Nat.find_min' candidates ⟨hz,hz',hv.trans eq.symm⟩⟩

end Collatz.Escape
