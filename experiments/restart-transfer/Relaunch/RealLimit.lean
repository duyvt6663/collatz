import Relaunch.Budget

/-!
Real partial sums for binary blocks A = 1, B = 110.
The choice of block is made from a real interval, without any parity condition.
-/

namespace Collatz.RestartStudy.RealLimit

open Filter Topology

noncomputable section

/-- Real state after `n` blocks. -/
def t (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => if -11/3 ≤ t x n then (3*t x n+1)/2 else (9*t x n+5)/8

/-- Reciprocal of the accumulated slope. -/
def q (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => if -11/3 ≤ t x n then q x n*(2/3) else q x n*(8/9)

/-- Partial sum at a block boundary. -/
def s (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if -11/3 ≤ t x n then s x n-q x n*(1/3) else s x n-q x n*(5/9)

theorem trapped {x : ℝ} (hx : -5 ≤ x ∧ x ≤ -1) (n : ℕ) :
    -5 ≤ t x n ∧ t x n ≤ -1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [t]
    split <;> constructor <;> linarith

theorem decay (x : ℝ) (n : ℕ) :
    0 ≤ q x n ∧ q x n ≤ (8/9)^n := by
  induction n with
  | zero => norm_num [q]
  | succ n ih =>
    rw [q, pow_succ]
    split <;> constructor <;> linarith

theorem invariant (x : ℝ) (n : ℕ) : s x n + q x n * t x n = x := by
  induction n with
  | zero => simp [s, q, t]
  | succ n ih =>
    calc
      _ = s x n + q x n * t x n := by
        rw [s, q, t]
        split_ifs <;> ring
      _ = x := ih

theorem estimate {x : ℝ} (hx : -5 ≤ x ∧ x ≤ -1) (n : ℕ) :
    |s x n - x| ≤ 5*(8/9)^n := by
  have e : s x n - x = -(q x n*t x n) := by linarith [invariant x n]
  rw [e, abs_neg, abs_mul, abs_of_nonneg (decay x n).1,
      abs_of_nonpos (show t x n ≤ 0 by linarith [trapped hx n])]
  have h := mul_le_mul_of_nonneg_left (show -(t x n) ≤ 5 by linarith [trapped hx n])
    (decay x n).1
  linarith [(decay x n).2]

theorem converges {x : ℝ} (hx : -5 ≤ x ∧ x ≤ -1) :
    Tendsto (s x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  have h : Tendsto (fun n : ℕ => (5:ℝ)*(8/9)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 8/9 by norm_num) (by norm_num)).const_mul (5:ℝ)
  exact squeeze_zero (fun n => abs_nonneg _) (estimate hx) h

theorem counterexample : Tendsto (s (-5/2)) atTop (𝓝 (-5/2)) :=
  converges (by constructor <;> norm_num)

/-- At x = −19/11, 1110 returns to x. The next 1 repeats the first state. -/
theorem prefix_return :
    let x : ℝ := -19/11
    let one := fun y : ℝ => (3*y+1)/2
    let back := one (one (one x))/2
    back = x ∧ one back = one x ∧ one x = -23/11 := by
  norm_num

/-- The real rule instead chooses 1111, breaking parity at the fourth bit. -/
theorem exit_odd_denominator :
    t (-19/11) 3 = -38/11 ∧ t (-19/11) 4 = -103/22 := by
  norm_num [t]

/-- Prepending 1110 to the greedy word adds −19/27 and scales by 16/27. -/
theorem prefix_limit :
    Tendsto (fun i => -19/27 + 16/27 * s (-19/11) i) atTop (𝓝 (-19/11)) := by
  have h := converges (x := -19/11) (by constructor <;> norm_num)
  have lim := tendsto_const_nhds (x := (-19/27 : ℝ)) |>.add (h.const_mul (16/27))
  norm_num at lim ⊢
  exact lim

end

end Collatz.RestartStudy.RealLimit
