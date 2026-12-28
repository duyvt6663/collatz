import Collatz.MCycles.Through84
import Collatz.RiseCapsR3.Cap22633.Complete

/-!
# Excluding nontrivial cycles through 85 local minima

`noMCyclesUpTo_84` uses the verified range below `2 ^ 40` and thirty rise bounds. A seventh
three-rise bound, below `2 ^ 22633` (`Collatz.RiseCapsR3.Cap22633`), carries the same comparison,
with the same rows and heights, through 85 local minima. No hypothesis. It fails at 86.

The same bound, added to the thirty-five of `noMCyclesUpTo_125_of_verified`, carries the
comparison that assumes the verified range below `2 ^ 71` from 125 to 126 local minima. It fails
at 127. Larger cycles and escaping trajectories remain open.

The two failures are stated with the heights of the two results.
-/

namespace Collatz.MCycles

open FourRiseBounds Floor36Bounds Floor40Bounds

namespace ThreeRiseBounds

theorem triple22633 : RiseCap.Valid ⟨3,22633,22660⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsR3.Cap22633.valid

/-- The thirty bounds of the result for 84 and a seventh three-rise bound. -/
def caps85 : List RiseCap :=
  caps84 ++ [⟨3,22633,22660⟩]

theorem caps85_valid : ∀ c ∈ caps85, c.Valid := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact caps84_valid c h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact triple22633

/-- One more local minimum breaks this particular comparison, with the heights of the result
below. -/
theorem check86_fails :
    checkAllRangesGen 40 874749 (10^21) 86 [42,65,220] rows72 caps85 = false := by
  decide +kernel

/-- The arithmetic comparison through 85 local minima, given the verified range. -/
theorem noMCyclesUpTo_85_of_verified (hV : VerifiedBelow (2 ^ 40)) : NoMCyclesUpTo 85 :=
  noMCyclesUpTo_of_verified_gen 40 874749 (10^21) 85 [42,65,220] rows72 caps85
    (by decide) hV height_slack_40_le caps85_valid (by decide +kernel)

end ThreeRiseBounds

/-- Every nontrivial cycle would have at least 86 local minima. No hypothesis. -/
theorem noMCyclesUpTo_85 : NoMCyclesUpTo 85 :=
  ThreeRiseBounds.noMCyclesUpTo_85_of_verified verifiedBelow_2pow40

/-! ## Given the verified range below `2 ^ 71` -/

namespace ThreeRiseBounds

/-- The thirty-five bounds of the result for 125 and the seventh three-rise bound. -/
def caps126 : List RiseCap :=
  caps125 ++ [⟨3,22633,22660⟩]

theorem caps126_valid : ∀ c ∈ caps126, c.Valid := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact caps125_valid c h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact triple22633

/-- One more local minimum breaks this particular comparison, with the heights of the result
below. -/
theorem check127_fails :
    checkAllRangesGen 71 1 (10^32) 127 [74,75,105,203] fareyRows caps126 = false := by
  decide +kernel

end ThreeRiseBounds

/-- Given the verified range below `2 ^ 71`, every nontrivial cycle would have at least 127
local minima. -/
theorem noMCyclesUpTo_126_of_verified (hV : VerifiedBelow (2^71)) : NoMCyclesUpTo 126 :=
  noMCyclesUpTo_of_verified_gen 71 1 (10^32) 126 [74,75,105,203] fareyRows
    ThreeRiseBounds.caps126 (by decide) hV (by simpa using height_slack_71_le)
    ThreeRiseBounds.caps126_valid (by decide +kernel)

/-- The same from the project's recorded range `2075 * 2 ^ 60` (claim C06). -/
theorem noMCyclesUpTo_126_of_verified_2075 (hV : VerifiedBelow (2075 * 2^60)) :
    NoMCyclesUpTo 126 :=
  noMCyclesUpTo_126_of_verified (verifiedBelow_mono (by decide) hV)

end Collatz.MCycles
