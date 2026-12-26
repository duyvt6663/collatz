import Collatz.MCycles.Through83
import Collatz.RiseCapsR3.Cap14197.Complete

/-!
# Excluding nontrivial cycles through 84 local minima

`noMCyclesUpTo_83` uses the verified range below `2 ^ 40` and twenty-nine rise bounds. A sixth
three-rise bound, below `2 ^ 14197` (`Collatz.RiseCapsR3.Cap14197`), carries the same comparison,
with the same rows and heights, through 84 local minima. No hypothesis. It fails at 85.

The same bound, added to the thirty-four of `noMCyclesUpTo_124_of_verified`, carries the
comparison that assumes the verified range below `2 ^ 71` from 124 to 125 local minima. It fails
at 126. Larger cycles and escaping trajectories remain open.

The two failures are stated with the heights of the two results.
-/

namespace Collatz.MCycles

open FourRiseBounds Floor36Bounds Floor40Bounds

namespace ThreeRiseBounds

theorem triple14197 : RiseCap.Valid ⟨3,14197,14227⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsR3.Cap14197.valid

/-- The twenty-nine bounds of the result for 83 and a sixth three-rise bound. -/
def caps84 : List RiseCap :=
  caps83 ++ [⟨3,14197,14227⟩]

theorem caps84_valid : ∀ c ∈ caps84, c.Valid := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact caps83_valid c h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact triple14197

/-- One more local minimum breaks this particular comparison, with the heights of the result
below. -/
theorem check85_fails :
    checkAllRangesGen 40 874749 (10^21) 85 [42,65,220] rows72 caps84 = false := by
  decide +kernel

/-- The arithmetic comparison through 84 local minima, given the verified range. -/
theorem noMCyclesUpTo_84_of_verified (hV : VerifiedBelow (2 ^ 40)) : NoMCyclesUpTo 84 :=
  noMCyclesUpTo_of_verified_gen 40 874749 (10^21) 84 [42,65,220] rows72 caps84
    (by decide) hV height_slack_40_le caps84_valid (by decide +kernel)

end ThreeRiseBounds

/-- Every nontrivial cycle would have at least 85 local minima. No hypothesis. -/
theorem noMCyclesUpTo_84 : NoMCyclesUpTo 84 :=
  ThreeRiseBounds.noMCyclesUpTo_84_of_verified verifiedBelow_2pow40

/-! ## Given the verified range below `2 ^ 71` -/

namespace ThreeRiseBounds

/-- The thirty-four bounds of the result for 124 and the sixth three-rise bound. -/
def caps125 : List RiseCap :=
  caps124 ++ [⟨3,14197,14227⟩]

theorem caps125_valid : ∀ c ∈ caps125, c.Valid := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact caps124_valid c h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact triple14197

/-- One more local minimum breaks this particular comparison, with the heights of the result
below. -/
theorem check126_fails :
    checkAllRangesGen 71 1 (10^32) 126 [74,75,105,203] fareyRows caps125 = false := by
  decide +kernel

end ThreeRiseBounds

/-- Given the verified range below `2 ^ 71`, every nontrivial cycle would have at least 126
local minima. -/
theorem noMCyclesUpTo_125_of_verified (hV : VerifiedBelow (2^71)) : NoMCyclesUpTo 125 :=
  noMCyclesUpTo_of_verified_gen 71 1 (10^32) 125 [74,75,105,203] fareyRows
    ThreeRiseBounds.caps125 (by decide) hV (by simpa using height_slack_71_le)
    ThreeRiseBounds.caps125_valid (by decide +kernel)

/-- The same from the project's recorded range `2075 * 2 ^ 60` (claim C06). -/
theorem noMCyclesUpTo_125_of_verified_2075 (hV : VerifiedBelow (2075 * 2^60)) :
    NoMCyclesUpTo 125 :=
  noMCyclesUpTo_125_of_verified (verifiedBelow_mono (by decide) hV)

end Collatz.MCycles
