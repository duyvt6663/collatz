import Collatz.Escape.Rivals
import Collatz.Escape.Trace

/-!
# Picking an origin before comparing scores

Among starts reaching a destination by a specified horizon, choose the
smallest positive integer and its first arrival. This is a forward test.
At a fixed horizon it uses only seeds up to the candidate itself.
-/

namespace Collatz.Escape
open Finset Cycles

/-- First visit by the least positive start reaching z through date L. -/
def firstAt (z L x n : ℕ) : Prop :=
  0 < x ∧ n ≤ L ∧ T₁^[n] x = z ∧
    ∀ y m : ℕ, 0 < y → m ≤ L → T₁^[m] y = z → x < y ∨ (x = y ∧ n ≤ m)

/-- The ordinary ordering at the same destination and time budget as N2795. -/
def firstOrigin (x n : ℕ) : Prop := firstAt (T₁^[n] x) (2*n) x n

theorem firstAt_exists {x n L : ℕ} (hx : 0 < x) (hn : n ≤ L) :
    ∃ y m, firstAt (T₁^[n] x) L y m := by
  classical
  have hs : ∃ y : ℕ, 0 < y ∧ ∃ m : ℕ, m ≤ L ∧ T₁^[m] y = T₁^[n] x :=
    ⟨x,hx,n,hn,rfl⟩
  obtain ⟨hp,ha⟩ := Nat.find_spec hs
  obtain ⟨hl,he⟩ := Nat.find_spec ha
  refine ⟨Nat.find hs,Nat.find ha,hp,hl,he,?_⟩
  intro z k hz hk e
  rcases (Nat.find_min' hs ⟨hz,k,hk,e⟩).lt_or_eq with h | h
  · exact Or.inl h
  · subst z
    exact Or.inr ⟨rfl,Nat.find_min' ha ⟨hk,e⟩⟩

/-- All states before the first visit exceed or equal the origin. -/
theorem firstAt_ascent {z L x n : ℕ} (h : firstAt z L x n) :
    ∀ i < n, x ≤ T₁^[i] x := by
  intro i hi
  have e : T₁^[n-i] (T₁^[i] x) = z := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le,h.2.2.1]
  exact (h.2.2.2 _ _ (iterate_T₁_pos h.1 i)
    ((Nat.sub_le n i).trans h.2.1) e).elim LT.lt.le (fun h => h.1.le)

/-- Repeating a state would give an earlier arrival at the same destination. -/
theorem firstAt_inj {z L x n : ℕ} (h : firstAt z L x n) :
    Set.InjOn (fun i : ℕ => T₁^[i] x) ↑(range n) := by
  have aux : ∀ i j : ℕ, i < j → j ≤ n → T₁^[i] x ≠ T₁^[j] x := by
    intro i j hij hj he
    have e : T₁^[n-j+i] x = z := by
      rw [Function.iterate_add_apply,he,← Function.iterate_add_apply,
        Nat.sub_add_cancel hj,h.2.2.1]
    have := h.2.1
    rcases h.2.2.2 x _ h.1 (by omega) e with lt | le
    · omega
    · omega
  intro i hi j hj he
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (aux i j lt (mem_range.mp hj).le he).elim
  · exact eq
  · exact (aux j i gt (mem_range.mp hi).le he.symm).elim

theorem firstOrigin_anti {x m n : ℕ} (le : n ≤ m) (h : firstOrigin x m) :
    firstOrigin x n := by
  refine ⟨h.1,by omega,rfl,?_⟩
  intro y j hy hj he
  have e : T₁^[m-n+j] y = T₁^[m] x := by
    rw [Function.iterate_add_apply,he,← Function.iterate_add_apply,Nat.sub_add_cancel le]
  rcases h.2.2.2 y _ hy (by omega) e with lt | ⟨eq,hn⟩
  · exact Or.inl lt
  exact Or.inr ⟨eq,by omega⟩

theorem firstOrigin_clear {x n : ℕ} (h : firstOrigin x n) : clear x n := by
  intro y hy le i j hi hj he
  have e : T₁^[n-i+j] y = T₁^[n] x := by
    rw [Function.iterate_add_apply,← he,← Function.iterate_add_apply,Nat.sub_add_cancel hi]
  rcases h.2.2.2 y _ hy (by omega) e with lt | ⟨eq,hn⟩
  · omega
  subst y
  have b : T₁^[n-j+i] x = T₁^[n] x := by
    rw [Function.iterate_add_apply,he,← Function.iterate_add_apply,Nat.sub_add_cancel hj]
  rcases h.2.2.2 x _ hy (by omega) b with lt | ⟨_,hm⟩
  · omega
  exact ⟨rfl, by omega⟩

theorem firstOrigin_of_clear {x n : ℕ} (hx : 0 < x) (h : clear x (2*n)) :
    firstOrigin x n := by
  refine ⟨hx,by omega,rfl,?_⟩
  intro y m hy hm e
  rcases lt_or_ge x y with lt | le
  · exact Or.inl lt
  have eq := h y hy le n m (by omega) hm e.symm
  exact Or.inr ⟨eq.1,eq.2.le⟩

theorem root_iff_firstOrigin {x : ℕ} (hx : 0 < x) :
    rootStart x ↔ ∀ n, firstOrigin x n := by
  rw [root_iff hx]
  exact ⟨fun h n => firstOrigin_of_clear hx (h _),fun h n => firstOrigin_clear (h n)⟩

end Collatz.Escape
