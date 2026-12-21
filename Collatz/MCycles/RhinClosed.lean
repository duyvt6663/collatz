import Collatz.MCycles.RhinExplicit
import Collatz.MCycles.RangeBridge

/-! Apply the independently proved denominator bound to W1482. -/
open Erdos1135.NumberTheory.Rhin

namespace OneRise

set_option exponentiation.threshold 400

theorem linear_form (u₀ u₁ u₂ : ℤ) (h : 2 ≤ linearFormHeight u₁ u₂) :
    (1 / (2 * (10 : ℝ) ^ 306)) * Real.rpow (linearFormHeight u₁ u₂ : ℝ) (-(133 / 10 : ℝ)) ≤
      |linearForm u₀ u₁ u₂| :=
  RhinExplicit.linearForm_lower_of_hanson Hanson.rangeLCM_le_three_pow u₀ u₁ u₂ h

/-- Unconditional discharge of the existential `LargeHeightBound` via Hanson's LCM bound. -/
theorem literalRhinLargeHeightBound : LargeHeightBound :=
  literalRhinLargeHeightBound_of_lcm 1 Nat.one_pos (fun N => by
    simpa using Hanson.rangeLCM_le_three_pow N)

/-- A weaker integer exponent avoids real powers in the cycle application. -/
theorem log_gap (d k : ℕ) (hk : 2 ≤ k) (hd : k ≤ d) (hd' : d ≤ 2*k) :
    1 / (2 * (10 : ℝ)^306 * (2*(k:ℝ))^14) ≤
      |(d:ℝ) * Real.log 2 - (k:ℝ) * Real.log 3| := by
  have height : linearFormHeight (d:ℤ) (-(k:ℤ)) = d := by
    simp [linearFormHeight, max_eq_left hd]
  have h := linear_form 0 (d:ℤ) (-(k:ℤ)) (by rw [height]; omega)
  rw [height] at h
  simp only [linearForm, Int.cast_zero, zero_add, Int.cast_natCast, Int.cast_neg,
    neg_mul, ← sub_eq_add_neg] at h
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0:ℝ) < d := lt_of_lt_of_le zero_lt_one hd1
  have hneg : Real.rpow (d:ℝ) (-(133/10 : ℝ)) = (Real.rpow (d:ℝ) (133/10 : ℝ))⁻¹ :=
    Real.rpow_neg hd0.le _
  rw [hneg] at h
  have hpow : Real.rpow (d:ℝ) (133/10 : ℝ) ≤ (2*(k:ℝ))^14 := by
    calc
      _ ≤ Real.rpow (d:ℝ) ((14:ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
      _ = (d:ℝ)^14 := Real.rpow_natCast _ _
      _ ≤ _ := pow_le_pow_left₀ hd0.le (by exact_mod_cast hd') _
  refine le_trans ?_ h
  rw [one_div, one_div, mul_inv]
  have hf : ((2*(k:ℝ))^14)⁻¹ ≤ (Real.rpow (d:ℝ) (133/10 : ℝ))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos hd0 _) hpow
  exact mul_le_mul_of_nonneg_left hf (by positivity)

end OneRise
