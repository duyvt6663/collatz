import Collatz.MCycles.Leg

/-! A strict local minimum is exactly a transition from an even input to
an odd one. Two consecutive minima determine a full ascent and descent. -/
namespace TwoRise
open Collatz

/-- The minimum is at date i+1, with dates i and i+2 on either side. -/
def Valley (x i : ℕ) : Prop :=
  T₁^[i+1] x < T₁^[i] x ∧ T₁^[i+1] x < T₁^[i+2] x

private theorem up_iff (v : ℕ) : v < T₁ v ↔ v % 2 = 1 := by
  unfold T₁
  split_ifs <;> omega

theorem valley_iff (x i : ℕ) :
    Valley x i ↔ T₁^[i] x % 2 = 0 ∧ T₁^[i+1] x % 2 = 1 := by
  unfold Valley
  rw [Function.iterate_succ_apply' T₁ (i+1), up_iff, Function.iterate_succ_apply']
  generalize T₁^[i] x = v
  unfold T₁
  split_ifs <;> omega

theorem pred_two (x i : ℕ) (hi : Valley x i) (hy : T₁^[i+1] x = 1) :
    T₁^[i] x = 2 := by
  have he := ((valley_iff x i).mp hi).1
  rw [Function.iterate_succ_apply'] at hy
  generalize T₁^[i] x = v at he hy ⊢
  unfold T₁ at hy
  rw [if_pos he] at hy
  omega

/-- The first even input after the earlier minimum begins the descent.
Another odd input before the next minimum would give an intermediate valley. -/
theorem between (x i j : ℕ) (hij : i < j) (hi : Valley x i) (hj : Valley x j)
    (hn : ∀ t, i < t → t < j → ¬ Valley x t) :
    ∃ k l, Leg (T₁^[i+1] x) (T₁^[j+1] x) k l := by
  have first := ((valley_iff x i).mp hi).2
  have last := ((valley_iff x j).mp hj).1
  have hit : ∃ t, i < t ∧ T₁^[t] x % 2 = 0 := ⟨j, hij, last⟩
  let p := Nat.find hit
  have hpe : i < p ∧ T₁^[p] x % 2 = 0 := Nat.find_spec hit
  have hpj : p ≤ j := Nat.find_min' hit ⟨hij, last⟩
  have hip : i+1 < p := by
    by_contra h
    have hp : p = i+1 := by omega
    rw [hp] at hpe
    omega
  have tail (t : ℕ) (lo : p ≤ t) (hi' : t ≤ j) : T₁^[t] x % 2 = 0 := by
    induction t, lo using Nat.le_induction with
    | base => exact hpe.2
    | succ t ht ih =>
      have he := ih (by omega)
      by_contra h
      exact hn t (by omega) (by omega) ((valley_iff x t).mpr ⟨he, by omega⟩)
  refine ⟨p-(i+1), j+1-p, by omega, by omega, ?_, ?_, ?_⟩
  · intro u hu
    rw [← Function.iterate_add_apply]
    have hne : T₁^[u+(i+1)] x % 2 ≠ 0 := by
      intro hz
      have hpu : p ≤ u+(i+1) := Nat.find_min' hit ⟨by omega, hz⟩
      omega
    omega
  · intro u hu
    rw [← Function.iterate_add_apply]
    exact tail _ (by omega) (by omega)
  · rw [← Function.iterate_add_apply, show p-(i+1)+(j+1-p)+(i+1) = j+1 by omega]

end TwoRise
