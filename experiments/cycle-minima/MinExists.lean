import Collatz.Statements

/-! Every periodic positive shortcut trajectory has a strict valley, including
when the minimum occurs at the chosen start of the period. -/
namespace TwoRise
open Collatz

theorem min_exists (x p : ℕ) (hx : 0 < x) (hp : 0 < p) (hr : T₁^[p] x = x) :
    ∃ i < p, T₁^[i+1] x < T₁^[i] x ∧ T₁^[i+1] x < T₁^[i+2] x := by
  have step (y : ℕ) (hy : 0 < y) : 0 < T₁ y ∧ T₁ y ≠ y := by
    unfold T₁
    split <;> omega
  have pos (i : ℕ) : 0 < T₁^[i] x := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (step _ ih).1
  have ne (i : ℕ) : T₁^[i+1] x ≠ T₁^[i] x := by
    rw [Function.iterate_succ_apply']
    exact (step _ (pos i)).2
  obtain ⟨i, hi, least⟩ := Finset.exists_min_image (Finset.range p)
    (fun j => T₁^[j+1] x) (Finset.nonempty_range_iff.mpr hp.ne')
  have hip := Finset.mem_range.mp hi
  refine ⟨i, hip, lt_of_le_of_ne ?_ (ne i), lt_of_le_of_ne ?_ (ne (i+1)).symm⟩
  · cases i with
    | zero =>
      have h := least (p-1) (Finset.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel hp, hr] at h
      exact h
    | succ j => exact least j (Finset.mem_range.mpr (by omega))
  · by_cases h : i+1 < p
    · exact least (i+1) (Finset.mem_range.mpr h)
    have eq : i+2 = p+1 := by omega
    rw [eq, Function.iterate_succ_apply' T₁ p, hr]
    exact least 0 (Finset.mem_range.mpr hp)

end TwoRise
