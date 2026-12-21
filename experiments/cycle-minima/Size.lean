import Mathlib.Data.Nat.Choose.Sum

namespace Hanson

set_option exponentiation.threshold 100000
set_option maxRecDepth 10000

private theorem block :
    (2 : ℕ)^903 * 3^602 * 7^258 * 43^42 * 5418 * 2^40 ≤ 3^1806 := by
  decide +kernel

private theorem power_bound {a i j n : ℕ} (ha : 0 < a) (h : i * 1806 ≤ j * n) :
    (a^i)^1806 ≤ (a^j)^n := by
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right ha h

private theorem remainder_bound (n r : ℕ) (hn : 2500 ≤ n) (hr : r * 1806 ≤ n + 7224) :
    ((5418 : ℕ)^r)^1806 ≤ 5418^n * (2^40)^n := by
  have hv : 13 * 7224 ≤ 40 * n := by omega
  rw [← Nat.pow_mul]
  calc
    5418^(r * 1806) ≤ 5418^(n + 7224) := Nat.pow_le_pow_right (by decide) hr
    _ = 5418^n * 5418^7224 := Nat.pow_add _ _ _
    _ ≤ 5418^n * (2^13)^7224 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ 5418^n * (2^40)^n := by
      apply Nat.mul_le_mul_left
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) hv

/-- Clear all four divisors at once. Their rounding errors contribute at most
    7224 extra powers of 5418, absorbed by the factor of 2^40 per block. -/
theorem size_bound (n : ℕ) (hn : 2500 ≤ n) :
    2^(n/2) * 3^(n/3) * 7^(n/7) * 43^(n/43) *
      1806^(n - n/2 - n/3 - n/7 - n/43) * 3^(n - n/2 - n/3 - n/7 - n/43) ≤ 3^n := by
  have h2 : n / 2 * 1806 ≤ 903 * n := by omega
  have h3 : n / 3 * 1806 ≤ 602 * n := by omega
  have h7 : n / 7 * 1806 ≤ 258 * n := by omega
  have h43 : n / 43 * 1806 ≤ 42 * n := by omega
  let r := n - n/2 - n/3 - n/7 - n/43
  have hr : r * 1806 ≤ n + 7224 := by unfold r; omega
  rw [Nat.mul_assoc _ (1806^r) (3^r), ← Nat.mul_pow]
  apply (Nat.pow_le_pow_iff_left (n := 1806) (by decide)).mp
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
  calc
    _ ≤ ((2^903)^n * (3^602)^n * (7^258)^n * (43^42)^n) * (5418^n * (2^40)^n) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (power_bound (by decide) h2)
          (power_bound (by decide) h3))
        (power_bound (by decide) h7))
        (power_bound (by decide) h43))
        (remainder_bound n r hn hr)
    _ = (2^903 * 3^602 * 7^258 * 43^42 * 5418 * 2^40)^n := by
      simp only [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ (3^1806)^n := Nat.pow_le_pow_left block n
    _ = (3^n)^1806 := by rw [← Nat.pow_mul, Nat.pow_mul']

end Hanson
