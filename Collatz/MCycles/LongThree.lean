import Collatz.MCycles.RhinClosed

/-! The logarithmic lower bound precludes returns with at least 10500 odd inputs.
    The proof only needs the gap and size conditions on the smallest minimum. -/
namespace ThreeRise
set_option exponentiation.threshold 400

private theorem pow_step (j : ℕ) (hj : 1500 ≤ j) :
    (16 * (j+1))^14 ≤ 2 * (16*j)^14 := by
  have h : 100 * (16 * (j+1)) ≤ 101 * (16*j) := by omega
  have hpow := Nat.pow_le_pow_left h 14
  rw [Nat.mul_pow, Nat.mul_pow 101] at hpow
  apply Nat.le_of_mul_le_mul_left (c := 100^14) _ (Nat.pow_pos (by decide))
  rw [← Nat.mul_assoc (100^14) 2]
  exact Nat.le_trans hpow (Nat.mul_le_mul_right _ (by decide +kernel))

private theorem double_lt {a b : ℕ} (h : a < b - 1) : 2 * a < b * 2 - 1 := by
  omega

set_option exponentiation.threshold 1500 in
/-- At j ≥ 1500 the polynomial grows by a factor of at most two per step. -/
theorem exponential (j : ℕ) (hj : 1500 ≤ j) :
    8 * 10^306 * (16*j)^14 < 2^j - 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [← Nat.add_assoc, Nat.pow_succ 2]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (pow_step (1500+t) (Nat.le_add_right _ _)))
    rw [Nat.mul_left_comm _ 2]
    exact double_lt ih

/-- The multiplicative gap implies an additive gap between two logarithms. -/
theorem upper (m k d : ℕ) (hm : 0 < m) (hgap : 3^k < 2^d)
    (hclose : (2^d - 3^k)*m < 4*3^k) :
    |(d:ℝ) * Real.log 2 - (k:ℝ) * Real.log 3| < 4 / (m:ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ : (3:ℝ)^k < 2^d := by exact_mod_cast hgap
  have h₂ : (↑((2:ℕ)^d - 3^k) : ℝ) * m < 4 * 3^k := by exact_mod_cast hclose
  rw [Nat.cast_sub hgap.le] at h₂
  push_cast at h₂
  have pos : (0:ℝ) < 3^k := by positivity
  have ht : (1:ℝ) < 2^d / 3^k := (one_lt_div pos).mpr h₁
  have he : Real.log ((2:ℝ)^d / 3^k) = (d:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3 := by
    rw [Real.log_div (by positivity) pos.ne', Real.log_pow, Real.log_pow]
  rw [← he, abs_of_pos (Real.log_pos ht)]
  refine lt_of_le_of_lt (Real.log_le_sub_one_of_pos (zero_lt_one.trans ht)) ?_
  rw [sub_lt_iff_lt_add, div_lt_iff₀ pos]
  field_simp
  linarith

theorem long_impossible (m k d : ℕ) (hm : 0 < m) (hk : 10500 ≤ k) (hkd : k ≤ d)
    (hd : d ≤ 2*k) (hmin : 2^(k/7) ≤ m+1) (hgap : 3^k < 2^d)
    (hclose : (2^d - 3^k)*m < 4*3^k) : False := by
  have hi := upper m k d hm hgap hclose
  have lo := OneRise.log_gap d k (by omega) hkd hd
  have hb : 8 * 10^306 * (2*k)^14 ≤ m := by
    calc
      _ ≤ 8 * 10^306 * (16*(k/7))^14 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ 2^(k/7) - 1 := (exponential (k/7) (by omega)).le
      _ ≤ m := by omega
  have hr : 8 * (10:ℝ)^306 * (2*(k:ℝ))^14 ≤ m := by exact_mod_cast hb
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have contra := lo.trans_lt hi
  rw [div_lt_div_iff₀ (by positivity) hm'] at contra
  linarith only [contra,hr]

end ThreeRise
