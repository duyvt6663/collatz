import Collatz.PeriodElevenReversals

/-!
# Adjacent gaps in an ordered list and the two signs of a count difference

The potential is twice the sum of products of distinct adjacent gaps.
The inequality compares the two children with complementary parities.
-/

namespace Collatz.PeriodEleven.Strip

open Finset

def energy (x : ℕ → ℤ) (n : ℕ) : ℤ :=
  (x n - x 0)^2 - ∑ i ∈ range n, (x (i+1) - x i)^2

theorem variation (b : ℕ → ℤ) (hb : ∀ i, b i = 0 ∨ b i = 1) (n : ℕ) :
    (b n - b 0)^2 ≤ ∑ i ∈ range n, (b (i+1) - b i)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    refine le_trans ?_ (add_le_add_left ih _)
    have key (u v w : ℤ) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
        (hw : w = 0 ∨ w = 1) : (w-u)^2 ≤ (v-u)^2 + (w-v)^2 := by
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
        rcases hw with rfl|rfl <;> decide
    exact key _ _ _ (hb 0) (hb n) (hb (n+1))

theorem energy_children (x b : ℕ → ℤ) (hb : ∀ i, b i = 0 ∨ b i = 1) (n : ℕ) :
    energy (fun i => x i + b i) n + energy (fun i => x i + (1 - b i)) n ≤
      2 * energy x n := by
  have key (i j : ℕ) :
      (x i + b i - (x j + b j))^2 + (x i + (1 - b i) - (x j + (1 - b j)))^2 =
        2 * (x i - x j)^2 + 2 * (b i - b j)^2 := by ring
  unfold energy
  rw [sub_add_sub_comm, key, ← sum_add_distrib]
  simp_rw [key]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith [variation b hb n]

/-- A repeated rank contributes a zero gap. -/
theorem erase_tie (a b c : ℤ) (h : b = c) :
    (b - a)^2 + (c - b)^2 = (c - a)^2 := by simp [h]

/-- Energy gains twice the new gap times the previous span. -/
theorem extend_energy (x : ℕ → ℤ) (n : ℕ) :
    energy x (n+1) = energy x n + 2*(x n - x 0)*(x (n+1) - x n) := by
  unfold energy
  rw [sum_range_succ]
  ring

theorem energy_nonneg (x : ℕ → ℤ) (hx : Monotone x) (n : ℕ) :
    0 ≤ energy x n := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    rw [extend_energy]
    exact add_nonneg ih (mul_nonneg (mul_nonneg (by decide)
      (sub_nonneg.mpr (hx (Nat.zero_le n)))) (sub_nonneg.mpr (hx (Nat.le_succ n))))

/-- The mistake cost for a stopped sign forecast equals a convexity remainder. -/
theorem sign_cost (g h : ℤ) :
    (if 0 ≤ g then max (-h) 0 else max h 0) =
    max h 0 - max g 0 - (if 0 ≤ g then h-g else 0) := by
  split <;> omega

/-- A fixed integer shift through a common smoothing kernel. -/
theorem convolution_difference (w z : ℤ → ℚ) (j a : ℤ) (m n : ℕ) :
    (∑ h ∈ range n, w h * (z (j + h + a + m) - z (j + h + a))) =
      ∑ i ∈ range m, ∑ h ∈ range n,
        w h * (z (j + h + a + (i+1 : ℕ)) - z (j + h + a + i)) := by
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_sum, sum_range_sub (fun i : ℕ => z (j + h + a + i))]
  simp

end Collatz.PeriodEleven.Strip
