import Collatz.MCycles.ManyChain

/-! Bound the number of odd inputs using the starting value and the number
    of rises. The estimate 3^41 ≤ 2^65 keeps every comparison integral. -/
namespace ManyRise
open TwoRise
set_option exponentiation.threshold 1000

/-- Store the exponent in thousandths to limit rounding loss along a chain. -/
def J : ℕ → ℕ
  | 0 => 0
  | t+1 => 1000 + (65*J t+40)/41

/-- Round up to an integer at the end. -/
def H (t : ℕ) := (J t+999)/1000

theorem H_pos {t : ℕ} (ht : 0 < t) : 0 < H t := by
  cases t with
  | zero => omega
  | succ t => rw [H, J]; omega

theorem H_le (t : ℕ) : H t ≤ 2^t-1 := by
  unfold H
  induction t with
  | zero => decide
  | succ t ih =>
    have h : 0 < (2:ℕ)^t := Nat.pow_pos (by decide)
    rw [J, Nat.pow_succ]
    omega

/-- A leg that starts at x must end at y with (y+1)^41 ≤ (x+1)^65. -/
theorem growth_41 {x y a b : ℕ} (leg : Leg x y a b) : (y+1)^41 ≤ (x+1)^65 := by
  have h₁ : 2^a*(y+1) ≤ 3^a*(x+1) := by
    rw [← leg.affine, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0 < (2:ℕ)) (Nat.le_add_right a b))) _
  have h₂ : ((3:ℕ)^a)^41 ≤ (2^a)^65 := by
    rw [← pow_mul, Nat.mul_comm a 41, pow_mul, ← pow_mul 2, Nat.mul_comm a 65, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < ((2:ℕ)^a)^41 by positivity)
  calc
    _ = (2^a*(y+1))^41 := (Nat.mul_pow _ _ _).symm
    _ ≤ (3^a*(x+1))^41 := Nat.pow_le_pow_left h₁ _
    _ ≤ (2^a)^65*(x+1)^41 := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_right _ h₂
    _ = (2^a)^41 * ((2^a)^24*(x+1)^41) := by rw [← Nat.mul_assoc, ← Nat.pow_add]
    _ ≤ (2^a)^41 * ((x+1)^24*(x+1)^41) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left leg.shift _))
    _ = (2^a)^41 * (x+1)^65 := by rw [← Nat.pow_add]

private theorem step {x y a b : ℕ} (leg : Leg x y a b) (n : ℕ) :
    (y+1)^n ≤ (x+1)^((65*n+40)/41) := by
  apply (Nat.pow_le_pow_iff_left (n := 41) (by decide)).mp
  calc
    _ = ((y+1)^41)^n := by rw [← pow_mul, Nat.mul_comm n, pow_mul]
    _ ≤ ((x+1)^65)^n := Nat.pow_le_pow_left (growth_41 leg) n
    _ ≤ ((x+1)^((65*n+40)/41))^41 := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

theorem scaled_height {m t x y K D : ℕ} (c : Chain m t x y K D) :
    (2^K)^1000 ≤ (x+1)^J t := by
  induction c with
  | nil x => simp [J]
  | @cons x y z a b t k d _ leg _ ih =>
    rw [Nat.pow_add, Nat.mul_pow, J, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left leg.shift _) (ih.trans (step leg (J t)))

theorem height {m t x y K D : ℕ} (c : Chain m t x y K D) : 2^K ≤ (x+1)^H t := by
  apply (Nat.pow_le_pow_iff_left (n := 1000) (by decide)).mp
  rw [← Nat.pow_mul (x+1)]
  exact (scaled_height c).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by unfold H; omega))

theorem floor {m t x y K D : ℕ} (c : Chain m t x y K D) (ht : 0 < t) :
    2^(K/H t) ≤ x+1 := by
  apply (Nat.pow_le_pow_iff_left (n := H t) (H_pos ht).ne').mp
  rw [← Nat.pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans (height c)

end ManyRise
