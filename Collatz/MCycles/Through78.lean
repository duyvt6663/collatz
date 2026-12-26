import Collatz.MCycles.Through72
import Collatz.Floor40.Cover

/-!
# Excluding nontrivial cycles through 78 local minima

`noMCyclesUpTo_72` uses the verified range below `2 ^ 36` and twenty-four rise bounds. With the
verified range below `2 ^ 40` (`Collatz.Floor40`), the same twenty-four bounds and the same rows
carry the comparison through 78 local minima. No hypothesis. It fails at 79. Larger cycles and
escaping trajectories remain open.
-/

namespace Collatz.MCycles

open FourRiseBounds Floor36Bounds

/-- Every positive integer below `2 ^ 40` reaches one. No hypothesis. -/
theorem verifiedBelow_2pow40 : VerifiedBelow (2 ^ 40) :=
  Collatz.Floor40.verifiedBelow_2pow40

/-- Outward slack per leg above `2^40`: `log₂(1 + (2/3) / 2^40) ≤ 874749 / 10^18`. -/
theorem height_slack_40_le :
    Real.log (1 + (2 / 3 : ℝ) / 2 ^ 40) / Real.log 2 ≤ 874749 / 10 ^ 18 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_div_iff₀ hl2 (by positivity)]
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (2 / 3 : ℝ) / 2 ^ 40)
  have h2 := Collatz.Cycles.log_two_gt
  have h3 : ((2 / 3 : ℝ) / 2 ^ 40) * 10 ^ 18 ≤
      874749 * ((69314718055994530941723212145817 : ℝ) / 10 ^ 32) := by
    norm_num
  linarith

namespace Floor40Bounds

/-- One more local minimum breaks this particular comparison. -/
theorem check79_fails :
    checkAllRangesGen 40 874749 (10^21) 79 [42,65,220] rows72 caps72 = false := by
  decide +kernel

/-- The arithmetic comparison through 78 local minima, given the verified range. -/
theorem noMCyclesUpTo_78_of_verified (hV : VerifiedBelow (2 ^ 40)) : NoMCyclesUpTo 78 :=
  noMCyclesUpTo_of_verified_gen 40 874749 (10^21) 78 [42,65,220] rows72 caps72
    (by decide) hV height_slack_40_le caps72_valid (by decide +kernel)

end Floor40Bounds

/-- Every nontrivial cycle would have at least 79 local minima. No hypothesis. -/
theorem noMCyclesUpTo_78 : NoMCyclesUpTo 78 :=
  Floor40Bounds.noMCyclesUpTo_78_of_verified verifiedBelow_2pow40

end Collatz.MCycles
