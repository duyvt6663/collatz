import Collatz.MCycles.Through82
import Collatz.RiseCapsR3.Cap8903.Complete

/-!
# Excluding nontrivial cycles through 83 local minima

`noMCyclesUpTo_82` uses the verified range below `2 ^ 40` and twenty-eight rise bounds. A fifth
three-rise bound, below `2 ^ 8903` (`Collatz.RiseCapsR3.Cap8903`), carries the same comparison,
with the same rows and heights, through 83 local minima. No hypothesis. It fails at 84.

The same bound, added to the thirty-three of `noMCyclesUpTo_123_of_verified`, carries the
comparison that assumes the verified range below `2 ^ 71` from 123 to 124 local minima. It fails
at 125. Larger cycles and escaping trajectories remain open.

The two failures are stated with the heights of the two results.
-/

namespace Collatz.MCycles

open FourRiseBounds Floor36Bounds Floor40Bounds

namespace ThreeRiseBounds

theorem triple8903 : RiseCap.Valid ⟨3,8903,8929⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsR3.Cap8903.valid

/-- The twenty-eight bounds of the result for 82 and a fifth three-rise bound. -/
def caps83 : List RiseCap :=
  caps82 ++ [⟨3,8903,8929⟩]

theorem caps83_valid : ∀ c ∈ caps83, c.Valid := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact caps82_valid c h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact triple8903

/-- One more local minimum breaks this particular comparison, with the heights of the result
below. -/
theorem check84_fails :
    checkAllRangesGen 40 874749 (10^21) 84 [42,65,220] rows72 caps83 = false := by
  decide +kernel

/-- The arithmetic comparison through 83 local minima, given the verified range. -/
theorem noMCyclesUpTo_83_of_verified (hV : VerifiedBelow (2 ^ 40)) : NoMCyclesUpTo 83 :=
  noMCyclesUpTo_of_verified_gen 40 874749 (10^21) 83 [42,65,220] rows72 caps83
    (by decide) hV height_slack_40_le caps83_valid (by decide +kernel)

end ThreeRiseBounds

/-- Every nontrivial cycle would have at least 84 local minima. No hypothesis. -/
theorem noMCyclesUpTo_83 : NoMCyclesUpTo 83 :=
  ThreeRiseBounds.noMCyclesUpTo_83_of_verified verifiedBelow_2pow40

/-! ## Given the verified range below `2 ^ 71` -/

namespace ThreeRiseBounds

/-- The thirty-three bounds of the result for 123 and the fifth three-rise bound. -/
def caps124 : List RiseCap :=
  caps123 ++ [⟨3,8903,8929⟩]

theorem caps124_valid : ∀ c ∈ caps124, c.Valid := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact caps123_valid c h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact triple8903

/-- One more local minimum breaks this particular comparison, with the heights of the result
below. -/
theorem check125_fails :
    checkAllRangesGen 71 1 (10^32) 125 [74,75,105,203] fareyRows caps124 = false := by
  decide +kernel

end ThreeRiseBounds

/-- Given the verified range below `2 ^ 71`, every nontrivial cycle would have at least 125
local minima. -/
theorem noMCyclesUpTo_124_of_verified (hV : VerifiedBelow (2^71)) : NoMCyclesUpTo 124 :=
  noMCyclesUpTo_of_verified_gen 71 1 (10^32) 124 [74,75,105,203] fareyRows
    ThreeRiseBounds.caps124 (by decide) hV (by simpa using height_slack_71_le)
    ThreeRiseBounds.caps124_valid (by decide +kernel)

/-- The same from the project's recorded range `2075 * 2 ^ 60` (claim C06). -/
theorem noMCyclesUpTo_124_of_verified_2075 (hV : VerifiedBelow (2075 * 2^60)) :
    NoMCyclesUpTo 124 :=
  noMCyclesUpTo_124_of_verified (verifiedBelow_mono (by decide) hV)

end Collatz.MCycles
