import Collatz.MCycles.Through89
import Collatz.Floor43

/-!
# Excluding nontrivial cycles through 93 local minima

`noMCyclesUpTo_89` uses the verified range below `2 ^ 40` and thirty-three rise bounds. With the verified
range below `2 ^ 43` (`Collatz.Floor43`), the same thirty-three bounds and the same rows carry the
comparison through 93 local minima. No hypothesis. It fails at 94 with the heights used. Larger cycles
and escaping trajectories remain open.
-/

namespace Collatz.MCycles

open FourRiseBounds Floor36Bounds Floor40Bounds ThreeRiseBounds MixedBounds

/-- Every positive integer below `2 ^ 43` reaches one. No hypothesis. -/
theorem verifiedBelow_2pow43 : VerifiedBelow (2 ^ 43) :=
  Collatz.Floor43.verifiedBelow_2pow43

/-- Outward slack per leg above `2^43`: `log₂(1 + (2/3) / 2^43) ≤ 109344 / 10^18`. -/
theorem height_slack_43_le :
    Real.log (1 + (2 / 3 : ℝ) / 2 ^ 43) / Real.log 2 ≤ 109344 / 10 ^ 18 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_div_iff₀ hl2 (by positivity)]
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (2 / 3 : ℝ) / 2 ^ 43)
  have h2 := Collatz.Cycles.log_two_gt
  have h3 : ((2 / 3 : ℝ) / 2 ^ 43) * 10 ^ 18 ≤
      109344 * ((69314718055994530941723212145817 : ℝ) / 10 ^ 32) := by
    norm_num
  linarith

namespace Floor43Bounds

/-- One more local minimum breaks this particular comparison. -/
theorem check94_fails :
    checkAllRangesGen 43 109344 (10^24) 94 [44,47,74,122] rows24 caps89 = false := by
  decide +kernel

/-- The arithmetic comparison through 93 local minima, given the verified range. -/
theorem noMCyclesUpTo_93_of_verified (hV : VerifiedBelow (2 ^ 43)) : NoMCyclesUpTo 93 :=
  noMCyclesUpTo_of_verified_gen 43 109344 (10^24) 93 [44,47,74,122] rows24 caps89
    (by decide) hV height_slack_43_le caps89_valid (by decide +kernel)

end Floor43Bounds

/-- Every nontrivial cycle would have at least 94 local minima. No hypothesis. -/
theorem noMCyclesUpTo_93 : NoMCyclesUpTo 93 :=
  Floor43Bounds.noMCyclesUpTo_93_of_verified verifiedBelow_2pow43

end Collatz.MCycles
