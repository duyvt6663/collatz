import Collatz.PeriodElevenZero

/-!
# Counting records and testing one terminal threshold

Finite components of the date-P count, the assignment of occupied
levels to cuts, and the signed comparison on a grid of ranks.
-/

namespace Collatz.PeriodEleven.Global

open Finset

/-- A common integer output with additive errors between 0 and B.
The denominator can be cleared before invoking this lemma. -/
theorem pin {a x y s t z B : ℕ} (hx : a*x + s = z) (hy : a*y + t = z)
    (ht : t ≤ B) : a*(x-y) ≤ B := by
  rw [Nat.mul_sub]
  omega

/-- Sum the costs of the rank classes, charging each maximum rank
only for the possible companion ranks and source levels. -/
theorem geometric (f : ℕ → ℕ) (C k : ℕ)
    (cap : ∀ j < k, f j ≤ C * 3^j) :
    2 * (∑ j ∈ range k, f j) + C ≤ C * 3^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (fun j hj => cap j (by omega))
    have a := cap k (by omega)
    rw [sum_range_succ, pow_succ, ← mul_assoc]
    omega

/-- Ordered pairs including the diagonal within each row. -/
theorem population (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, f j)^2 ≤ (n : ℝ) * ∑ j ∈ range n, (f j)^2 := by
  simpa using (sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) f)

/-- Each straddling pair forces its level into a prescribed band.
Here x and y have already had the common time trend subtracted. -/
theorem localize {j x y c B : ℤ}
    (hx : |x-j| ≤ B) (hy : |y-(j+1)| ≤ B)
    (split : (x ≤ c ∧ c < y) ∨ (y ≤ c ∧ c < x)) : |j-c| ≤ B := by
  rw [abs_le] at *
  omega

/-- A monotone array of low-side indicators with an active link
locates the threshold uniquely, including ranks tied to an endpoint. -/
theorem locate (b : ℕ → ℤ) (i n : ℕ)
    (bounds : ∀ j ≤ n, b j = 0 ∨ b j = 1)
    (order : ∀ j < n, b (j+1) ≤ b j)
    (hi : i < n) (up : b i - b (i+1) = 1) (j : ℕ) (hj : j ≤ n) :
    b j = if j ≤ i then 1 else 0 := by
  have mono : ∀ p q, p ≤ q → q ≤ n → b q ≤ b p := by
    intro p q hp
    induction q, hp using Nat.le_induction with
    | base => intro; exact le_rfl
    | succ q _ ih =>
      intro hq
      exact le_trans (order q (by omega)) (ih (by omega))
  have h₁ := bounds i (by omega)
  have h₂ := bounds (i+1) (by omega)
  have h₃ := bounds j hj
  split
  · have := mono j i (by omega) (by omega)
    omega
  · have := mono (i+1) j (by omega) hj
    omega

/-- Downward links are the only additional cost in the weighted sum.
The cap A is only needed on upward links. -/
theorem signed_grid (b S : ℕ → ℤ) (n A K : ℕ)
    (low : ∀ i < n, -(K : ℤ) ≤ S i)
    (high : ∀ i < n, b (i+1) < b i → S i ≤ (A : ℤ)) :
    ∑ i ∈ range n, (b i - b (i+1)) * S i ≤
      (b 0 - b n) * A + ((K : ℤ) + A) *
        ∑ i ∈ range n, max 0 (b (i+1) - b i) := by
  have tel : ∑ i ∈ range n, (b i - b (i+1)) = b 0 - b n := by
    simpa only [sub_eq_add_neg, neg_neg, add_comm] using (sum_range_sub (fun i => - b i) n)
  rw [← tel, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have h := mem_range.mp hi
  by_cases a : b (i+1) < b i
  · rw [max_eq_left (by omega), mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (high i h a) (by omega)
  · rw [max_eq_right (by omega)]
    nlinarith [mul_le_mul_of_nonpos_left (low i h) (show b i - b (i+1) ≤ 0 by omega)]

/-- Charge proxy errors separately on the two roles. -/
theorem replace (l r x y : ℤ) :
    l-r ≤ max 0 (x-y) + |l-x| + |r-y| := by
  have h₁ := le_abs_self (l-x)
  have h₂ := neg_le_abs (r-y)
  have h₃ := le_max_right (0:ℤ) (x-y)
  omega

end Collatz.PeriodEleven.Global
