import Collatz.PeriodEleven

/-!
# One rank threshold and finite tests on binary prefixes

These counting and arithmetic steps are independent of the limit estimates.
-/

namespace Collatz.PeriodEleven.Single
open Collatz.Affine Collatz.Cycles Finset

theorem even_deadline (x h : ℕ) : HitsBy (2*x) (h+1) ↔ HitsBy x h := by
  have he : T₁ (2*x) = x := by rw [T₁_even (by omega)]; omega
  constructor
  · rintro ⟨_ | t, ht, hv⟩
    · change 2*x = 1 at hv
      omega
    rw [Function.iterate_succ_apply, he] at hv
    exact ⟨t, by omega, hv⟩
  · rintro ⟨t, ht, hv⟩
    exact ⟨t+1, by omega, by rw [Function.iterate_succ_apply, he, hv]⟩

theorem erase (x t h : ℕ) : HitsBy (2^t*x) (h+t) ↔ HitsBy x h := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, even_deadline, ih]

theorem erase_clock (x t : ℕ) :
    T₁^[t] (2^t*x) = x ∧ oddCount (2^t*x) t = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply, oddCount_succ_left,
      T₁_even (by omega)]
    simp [ih.1, ih.2]

theorem later (x y s t : ℕ) (h : T₁^[s] x = T₁^[s] y) :
    T₁^[s+t] x = T₁^[s+t] y := by
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_add_apply, h]

/-- At a first crossing the deficit is at most N in doubled units. -/
theorem crossing {t j N : ℕ} (h : 2^t < 2^(N+1) * 3^j) :
    t ≤ N + 2*j := by
  have k : (2:ℕ)^t < 2^(N+1+2*j) := by
    rw [pow_add, pow_mul]
    exact h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) j))
  by_contra! hn
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) k

theorem witness {j c t T g err : ℕ}
    (late : 2*g + t ≤ T + err) (depth : 2*j + err < 2*c + t) :
    2*(j+g) < 2*c+T := by omega

theorem exclusion {j c N T g err : ℕ}
    (early : T ≤ 2*g + N + err) (near : 2*c + N + err < 2*j) :
    2*c+T < 2*(j+g) := by omega

theorem telescope (p : ℕ → ℝ) (m : ℕ)
    (ev : ℕ → ℝ) (h : ∀ i < m, 2*ev i = p i) :
    (∑ i ∈ range m, p (i+1)) - 2 * (∑ i ∈ range m, ev i) = p m - p 0 := by
  rw [mul_sum, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range m, (p (i+1) - p i) := by
      apply sum_congr rfl
      intro i hi
      rw [h i (mem_range.mp hi)]
    _ = _ := sum_range_sub p m

theorem endpoint (left right last : Bool) :
    ((last && !left && right).toNat : ℤ) ≤
      (right.toNat : ℤ) - left.toNat + (left && !right).toNat := by
  cases left <;> cases right <;> cases last <;> decide

theorem parity_budget (s e p r n : ℝ) (hr : 0 < r) (hp : 0 < p)
    (length : n ≤ 2*0.000000663*r) (size : s ≤ n*p)
    (bias : r*(s-2*e) ≤ 1.5*s) :
    s-2*e ≤ 0.000001989*p := by
  apply le_of_mul_le_mul_left _ hr
  nlinarith [mul_le_mul_of_nonneg_right length hp.le]

theorem ppm_slack : (1.989 : ℝ) + 0.004 < 2 := by norm_num

/-- Agreement at a common level after the same number of initial halvings. -/
theorem lower_pair {x y t h j : ℕ}
    (hs : T₁^[t+h] (2^t*x) = T₁^[t+h] (2^t*y))
    (ho : j + oddCount (2^t*x) (t+h) = j + oddCount (2^t*y) (t+h)) :
    T₁^[h] x = T₁^[h] y ∧ oddCount x h = oddCount y h := by
  rw [Nat.add_comm t h, Function.iterate_add_apply, Function.iterate_add_apply,
      (erase_clock x t).1, (erase_clock y t).1] at hs
  rw [oddCount_add, oddCount_add, (erase_clock x t).1, (erase_clock y t).1,
      (erase_clock x t).2, (erase_clock y t).2] at ho
  exact ⟨hs, by omega⟩

theorem pair_mass {ι : Type*} (s : Finset ι) (n : ι → ℝ) :
    (∑ i ∈ s, n i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, n i^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) n

/-- One zero block followed by the correction from the position of the cut. -/
theorem side_bounds (a j c t g b : ℤ) (ha : 0 < a)
    (hlo : b - a - a ≤ 2*g + t) (hhi : 2*g + t ≤ b + 10*a) :
    (t = 2*(j-c) + 12*a → 2*(j+g) < 2*c + b) ∧
    (t = 2*(j-c) - 12*a → 2*c + b < 2*(j+g)) := by
  omega

end Collatz.PeriodEleven.Single
