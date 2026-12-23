import Collatz.MCycles.TwoMinima
import Collatz.MCycles.SinglePath

/-! Track a single putative counterexample for the unshortened map. -/
namespace TwoRise
open Collatz

/-- The skipped intermediate value on an odd step is twice the next
    shortcut value. The inequality on the date is strict in that case. -/
theorem align (x i : ℕ) :
    ∃ j : ℕ, (i ≤ 2*j ∧ T^[i] x = T₁^[j] x) ∨
      (i < 2*j ∧ T^[i] x = 2 * T₁^[j] x) := by
  induction i with
  | zero => exact ⟨0, Or.inl ⟨le_rfl, rfl⟩⟩
  | succ i ih =>
    obtain ⟨j, ⟨hij,hstate⟩ | ⟨hij,hstate⟩⟩ := ih
    · refine ⟨j+1, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstate]
      generalize T₁^[j] x = v
      unfold T T₁
      split_ifs <;> omega
    · refine ⟨j, Or.inl ⟨by omega, ?_⟩⟩
      rw [Function.iterate_succ_apply', hstate]
      generalize T₁^[j] x = v
      unfold T
      split_ifs <;> omega

/-- For every single positive start missing 1 under the ordinary Collatz
    rule, either the ordinary trajectory tends to infinity or it reaches
    a vertex of a shortcut cycle with at least three distinct minima. -/
theorem permanent (x : ℕ) (hx : 0 < x) (miss : ¬ ReachesOne x) :
    (∀ B : ℕ, ∃ N : ℕ, ∀ i ≥ N, B < T^[i] x) ∨
    ∃ i m : ℕ, 3 ≤ m ∧ IsMCycle m (T^[i] x) := by
  rcases single_path up_to_two x hx miss with he | ⟨j,m,hm,hc⟩
  · left
    intro B
    obtain ⟨N,hN⟩ := he B
    refine ⟨2*N, fun i hi => ?_⟩
    obtain ⟨j,hij⟩ := align x i
    have h := hN j (by omega)
    omega
  · obtain ⟨i,hi⟩ := lift_date x j
    exact Or.inr ⟨i,m,hm,hi.symm ▸ hc⟩

/-- Even infinitely many returns below any one ceiling force a cycle
    with at least three minima if this same start misses 1. -/
theorem bounded_returns (x B : ℕ) (hx : 0 < x) (miss : ¬ ReachesOne x)
    (returns : ∀ N : ℕ, ∃ i ≥ N, T^[i] x ≤ B) :
    ∃ i m : ℕ, 3 ≤ m ∧ IsMCycle m (T^[i] x) := by
  rcases permanent x hx miss with esc | cycle
  · obtain ⟨N,hN⟩ := esc B
    obtain ⟨i,hi,hle⟩ := returns N
    exact (not_lt_of_ge hle (hN i hi)).elim
  · exact cycle

end TwoRise
