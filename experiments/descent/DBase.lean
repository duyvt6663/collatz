import Collatz.Cycles
import ManySmall

/-! Ordinary and shortcut reachability, and the least exception among starts
    which are not divisible by three. -/
namespace Descent
open Collatz Cycles

def Eligible (m : ℕ) : Prop := 36000 ≤ m ∧ m%4 = 3 ∧ m%3 ≠ 0

theorem hit_iff (x : ℕ) : ReachesOne x ↔ ∃ i, T₁^[i] x = 1 := by
  constructor
  · rintro ⟨i,hi⟩
    have h : ∃ j : ℕ, T^[i] x = T₁^[j] x ∨ T^[i] x = 2*T₁^[j] x := by
      clear hi
      induction i with
      | zero => exact ⟨0,Or.inl rfl⟩
      | succ i ih =>
        obtain ⟨j,h|h⟩ := ih
        · refine ⟨j+1, ?_⟩
          rw [Function.iterate_succ_apply',h,Function.iterate_succ_apply',T,T₁]
          split <;> omega
        · exact ⟨j,Or.inl (by rw [Function.iterate_succ_apply',h,T]; split <;> omega)⟩
    obtain ⟨j,h|h⟩ := h
    · exact ⟨j,h.symm.trans hi⟩
    · omega
  · rintro ⟨j,hj⟩
    obtain ⟨i,_,hi⟩ := exists_iterate_T_eq_iterate_T₁ j x
    exact ⟨i,hi.trans hj⟩

theorem miss_next {x : ℕ} (miss : ¬ ReachesOne x) (i : ℕ) :
    ¬ ReachesOne (T₁^[i] x) := by
  intro hit
  obtain ⟨j,hj⟩ := (hit_iff _).mp hit
  exact miss ((hit_iff _).mpr ⟨j+i,by rw [Function.iterate_add_apply,hj]⟩)

theorem large {x : ℕ} (hx : 0 < x) (miss : ¬ ReachesOne x) (i : ℕ) :
    36000 ≤ T₁^[i] x := by
  by_contra! h
  exact miss_next miss i ((hit_iff _).mpr (ManyRise.small_hit _ (iterate_T₁_pos hx i) h))

theorem unit_forward {x : ℕ} (h : x%3 ≠ 0) (i : ℕ) : T₁^[i] x % 3 ≠ 0 := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize T₁^[i] x = y at ih ⊢
    unfold T₁
    split <;> omega

theorem residue {x : ℕ} (hx : 1 < x) (h : ∀ k : ℕ, x ≤ T₁^[k] x) : x%4 = 3 := by
  have h1 : x ≤ T₁ x := h 1
  have h2 : x ≤ T₁ (T₁ x) := h 2
  unfold T₁ at h1 h2
  split_ifs at h1 h2 <;> omega

end Descent
