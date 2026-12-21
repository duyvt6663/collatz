import Collatz.MCycles.ThreeBounds
import Collatz.MCycles.ThreeDates
import Collatz.MCycles.Counterexample

/-! Project statements and their consequence for one ordinary trajectory. -/
namespace ThreeRise
open Collatz

/-- The three-minimum case is impossible, even at a cyclic shift of a valley. -/
theorem no_three (x : ℕ) : ¬ IsMCycle 3 x := by
  intro hc
  obtain ⟨m,n,r,a,b,c,d,e,f,A,B,C,hmn⟩ := decompose x hc
  obtain ⟨hm,hn,_⟩ := three_legs A B C
  exact hmn (hm.trans hn.symm)

/-- No external numerical verification hypothesis. -/
theorem up_to_three : Collatz.NoMCyclesUpTo 3 := by
  intro t ht x hx hcycle
  by_cases h : t = 3
  · subst t
    exact no_three x hcycle
  exact TwoRise.up_to_two t (by omega) x hx hcycle

/-- This alternative is about the actual ordinary orbit from x.
    The count of strict local minima uses the project's shortcut convention. -/
theorem permanent (x : ℕ) (hx : 0 < x) (miss : ¬ ReachesOne x) :
    (∀ B : ℕ, ∃ N : ℕ, ∀ i ≥ N, B < T^[i] x) ∨
    ∃ i t : ℕ, 4 ≤ t ∧ IsMCycle t (T^[i] x) := by
  rcases TwoRise.permanent x hx miss with esc | ⟨i,t,ht,hc⟩
  · exact Or.inl esc
  · have h : t ≠ 3 := by
      intro he
      subst t
      exact no_three _ hc
    exact Or.inr ⟨i,t,by omega,hc⟩

theorem bounded_returns (x B : ℕ) (hx : 0 < x) (miss : ¬ ReachesOne x)
    (returns : ∀ N : ℕ, ∃ i ≥ N, T^[i] x ≤ B) :
    ∃ i t : ℕ, 4 ≤ t ∧ IsMCycle t (T^[i] x) := by
  rcases permanent x hx miss with esc | cycle
  · obtain ⟨N,hN⟩ := esc B
    obtain ⟨i,hi,hle⟩ := returns N
    exact (not_lt_of_ge hle (hN i hi)).elim
  · exact cycle

end ThreeRise
