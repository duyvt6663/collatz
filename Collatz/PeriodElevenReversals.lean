import Collatz.PeriodElevenRows

/-!
# Three affine trajectories driven by the same binary digits

The weight is the product of adjacent rank gaps, stopped at the first
tie. We sum over all actual lifts by the same high quotient.
-/

namespace Collatz.PeriodEleven.Reversals

open Collatz.Cycles Collatz.Affine Finset

def bit (x : ℕ) : ℤ := ↑(x % 2)

theorem two_children (g h : ℤ) (x y z : ℕ) :
    (g + bit y - bit x) * (h + bit z - bit y) +
    (g + (1 - bit y) - (1 - bit x)) * (h + (1 - bit z) - (1 - bit y)) ≤
      2 * (g * h) := by
  have hs : (bit y - bit x) * (bit z - bit y) ≤ 0 := by
    unfold bit
    by_cases hy : y % 2 = 0
    · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  linarith

/-- Adjacent gaps increase by differences of the three departure parities. -/
def weight : ℕ → ℤ → ℤ → ℕ → ℕ → ℕ → ℤ
  | 0, g, h, _, _, _ => g * h
  | n+1, g, h, x, y, z =>
    if g = 0 ∨ h = 0 then 0 else
      weight n (g + bit y - bit x) (h + bit z - bit y) (T₁ x) (T₁ y) (T₁ z)

private theorem split_sum (f : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ range (2*m), f j =
      (∑ i ∈ range m, f (2*i)) + ∑ i ∈ range m, f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ,
      sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

private theorem next_lift (x a q : ℕ) :
    bit (x + 3^a * (2*q)) = bit x ∧
    T₁ (x + 3^a * (2*q)) = T₁ x + 3^(x%2+a)*q := by
  rw [show x + 3^a * (2*q) = x + 2^1 * (3^a*q) by ring]
  constructor
  · simp [bit, Nat.add_mod]
  · have he := iterate_add_two_pow_mul x (3^a*q) 1
    simpa [oddCount, pow_add, mul_assoc] using he

private theorem flip (x a : ℕ) : bit (x + 3^a) = 1 - bit x := by
  have ha : 3^a % 2 = 1 := by
    induction a with
    | zero => rfl
    | succ a ih => rw [pow_succ, Nat.mul_mod, ih]
  unfold bit
  rw [Nat.add_mod, ha]
  omega

/-- No independence of the three parities is required. -/
theorem stopped_product (n : ℕ) (g h : ℤ) (x y z a b c : ℕ) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    ∑ q ∈ range (2^n), weight n g h (x + 3^a*q) (y + 3^b*q) (z + 3^c*q)
      ≤ (2 : ℤ)^n * (g*h) := by
  induction n generalizing g h x y z a b c with
  | zero => simp [weight]
  | succ n ih =>
    by_cases ht : g = 0 ∨ h = 0
    · rcases ht with rfl | rfl <;> simp [weight]
    have step (u v w : ℕ) :
        ∑ q ∈ range (2^n), weight (n+1) g h (u + 3^a*(2*q))
          (v + 3^b*(2*q)) (w + 3^c*(2*q)) ≤
        (2 : ℤ)^n * ((g + bit v - bit u) * (h + bit w - bit v)) := by
      simp only [weight, if_neg ht, (next_lift _ _ _).1, (next_lift _ _ _).2]
      exact ih _ _ _ _ _ _ _ _ (by unfold bit; omega) (by unfold bit; omega)
    rw [pow_succ' (2 : ℕ), split_sum]
    have odd (u i q : ℕ) : u + 3^i*(2*q+1) = (u + 3^i) + 3^i*(2*q) := by ring
    simp only [odd]
    refine le_trans (add_le_add (step x y z) (step (x+3^a) (y+3^b) (z+3^c))) ?_
    rw [flip, flip, flip, ← mul_add, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (two_children g h x y z) (by positivity)

end Collatz.PeriodEleven.Reversals
