import Collatz.Statements

/-! An ascent and descent between two local minima on the shortcut orbit. -/
namespace TwoRise
open Collatz

structure Leg (x y k l : ℕ) : Prop where
  up : 0 < k
  down : 0 < l
  odds : ∀ i < k, T₁^[i] x % 2 = 1
  evens : ∀ i < l, T₁^[k+i] x % 2 = 0
  arrival : T₁^[k+l] x = y

namespace Leg
variable {x y k l : ℕ}

theorem first (h : Leg x y k l) : x % 2 = 1 := h.odds 0 h.up

theorem pos (h : Leg x y k l) : 0 < x := by
  have := h.first
  omega

theorem from_one (h : Leg x y k l) (hx : x = 1) : y = 1 ∧ k = 1 ∧ l = 1 := by
  subst x
  have hk : k = 1 := by
    have := h.up
    by_contra he
    have hf : T₁^[1] 1 % 2 = 1 := h.odds 1 (by omega)
    exact absurd hf (by decide)
  subst k
  have hl : l = 1 := by
    have := h.down
    by_contra he
    have hf : T₁^[1+1] 1 % 2 = 0 := h.evens 1 (by omega)
    exact absurd hf (by decide)
  subst l
  exact ⟨h.arrival.symm, rfl, rfl⟩

private theorem climb (h : Leg x y k l) (i : ℕ) (hi : i ≤ k) :
    2^i * (T₁^[i] x + 1) = 3^i * (x+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ho := h.odds i hi
    have hu : 2 * (T₁ (T₁^[i] x) + 1) = 3 * (T₁^[i] x + 1) := by
      generalize T₁^[i] x = v at ho ⊢
      unfold T₁
      rw [if_neg (by omega)]
      omega
    rw [Function.iterate_succ_apply', Nat.pow_succ, Nat.mul_assoc, hu, mul_left_comm,
        ih (by omega), Nat.pow_succ', Nat.mul_assoc]

private theorem fall (h : Leg x y k l) (i : ℕ) (hi : i ≤ l) :
    2^i * T₁^[k+i] x = T₁^[k] x := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he := h.evens i hi
    have hv : 2 * T₁ (T₁^[k+i] x) = T₁^[k+i] x := by
      generalize T₁^[k+i] x = v at he ⊢
      unfold T₁
      rw [if_pos he]
      omega
    rw [Nat.add_succ k i, Function.iterate_succ_apply', Nat.pow_succ, Nat.mul_assoc, hv]
    exact ih (by omega)

theorem shift (h : Leg x y k l) : 2^k ≤ x+1 := by
  have hv := h.climb k le_rfl
  have hd : 2^k ∣ x+1 := by
    apply ((show Nat.Coprime 2 3 by decide).pow k k).dvd_of_dvd_mul_left
    exact ⟨_, hv.symm⟩
  exact Nat.le_of_dvd (Nat.succ_pos _) hd

theorem affine (h : Leg x y k l) : 2^(k+l)*y + 2^k = 3^k*(x+1) := by
  have hv := h.fall l le_rfl
  rw [h.arrival] at hv
  rw [pow_add, Nat.mul_assoc, hv, ← h.climb k le_rfl, Nat.mul_add, mul_one]

theorem interval (h : Leg x y k l) :
    3^k*x < 2^(k+l)*y ∧ 2^(k+l)*y < 3^k*(x+1) := by
  have eq := h.affine
  have lt : (2:ℕ)^k < 3^k := Nat.pow_lt_pow_left (by decide) h.up.ne'
  have hp : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  rw [Nat.mul_add, Nat.mul_one] at eq ⊢
  omega

/-- The next minimum is controlled by the smaller one even if the next climb
    is much longer. -/
theorem growth (h : Leg x y k l) : y+1 ≤ (x+1)^2 := by
  have hr : 2^k*(y+1) ≤ 3^k*(x+1) := by
    rw [← h.affine, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0 < (2:ℕ)) (Nat.le_add_right k l))) _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k by exact Nat.pow_pos (by decide))
  calc
    _ ≤ 3^k * (x+1) := hr
    _ ≤ (2*2)^k * (x+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2^k * (2^k * (x+1)) := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ 2^k * (x+1)^2 := by
      rw [sq (x+1)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.shift)

end Leg
end TwoRise
