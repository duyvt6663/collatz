import Collatz.MCycles.ManyBounds
import Collatz.MCycles.ManyRotate

/-! Exact finite decision problem for each count, separate from an arithmetic
    filter which can reject many counts without enumerating actual orbits. -/
namespace ManyRise
open Collatz

/-- Search possible minima and shortcut periods only up to the proved limits. -/
def candidate (t : ℕ) : Prop :=
  ∃ x : Fin (minCap t), ∃ d : Fin (2*oddCap t),
    36000 ≤ x.val ∧ 0 < d.val ∧ Period t x.val d.val

instance (t : ℕ) : Decidable (candidate t) := by
  unfold candidate
  infer_instance

/-- An exact decision problem, even for counts beyond the range where the
    arithmetic tests on powers alone succeed. -/
theorem exact_test (t : ℕ) :
    (∃ x : ℕ, 2 < x ∧ IsMCycle t x) ↔ candidate t := by
  constructor
  · rintro ⟨x,hx,hc⟩
    obtain ⟨i,K,D,b,_,hper⟩ := cycle_bounds hx hc
    have hd := b.time
    have hk := b.odd
    have ht := b.positive
    have hf := b.falls
    have dp : 0 < D := by omega
    exact ⟨⟨_,b.minimum⟩,⟨D,by omega⟩,b.large,dp,rotate hper dp i⟩
  · rintro ⟨x,d,hx,hd,h⟩
    exact ⟨x.val,by omega,by omega,d.val,hd,h⟩

/-- The finite test has a computable truth value. Its general bound can be
    much larger than practical search sizes. -/
def passes (t : ℕ) : Bool := !decide (candidate t)

theorem passes_iff (t : ℕ) : passes t = true ↔ ∀ x : ℕ, 2 < x → ¬ IsMCycle t x := by
  simp only [passes, Bool.not_eq_true', decide_eq_false_iff_not, ← exact_test,
    not_exists, not_and]

theorem through_iff (T : ℕ) :
    NoMCyclesUpTo T ↔ ∀ t : Fin (T+1), passes t.val = true := by
  constructor
  · intro h t
    exact (passes_iff _).mpr (h t.val (by omega))
  · intro h t ht
    exact (passes_iff _).mp (h ⟨t, by omega⟩)

end ManyRise
