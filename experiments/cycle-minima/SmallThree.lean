import Collatz.Statements

/-! All starts from 1 through 349 lie in the shortcut loop after 90 steps.
A return at an arbitrary positive date then forces membership in the loop. -/
namespace ThreeRise
open Collatz

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem small_check :
    ∀ i : Fin 349, T₁^[90] (i.val+1) = 1 ∨ T₁^[90] (i.val+1) = 2 := by
  decide +kernel

theorem small_orbit (m t : ℕ) (hm : 0 < m) (hsmall : m < 350) (ht : 90 ≤ t) :
    T₁^[t] m = 1 ∨ T₁^[t] m = 2 := by
  induction t, ht using Nat.le_induction with
  | base =>
    have h := small_check ⟨m-1, by omega⟩
    change T₁^[90] (m-1+1) = 1 ∨ T₁^[90] (m-1+1) = 2 at h
    rw [Nat.sub_add_cancel hm] at h
    exact h
  | succ t _ ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h
    · rw [h]
      exact Or.inr rfl
    · rw [h]
      exact Or.inl rfl

/-- No bound on the return time or primitivity of the period is needed. -/
theorem small_return (m d : ℕ) (hm : 0 < m) (hsmall : m < 350) (hd : 0 < d)
    (hodd : m % 2 = 1) (hr : T₁^[d] m = m) : m = 1 := by
  have h := small_orbit m (d * 90) hm hsmall (Nat.le_mul_of_pos_left 90 hd)
  rw [Function.iterate_mul, Function.iterate_fixed hr] at h
  omega

end ThreeRise
