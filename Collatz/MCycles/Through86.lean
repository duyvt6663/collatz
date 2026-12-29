import Collatz.MCycles.Through85
import Collatz.FourRise.Size852.Complete

/-!
# Excluding nontrivial cycles through 86 local minima

A four-rise bound below `2 ^ 852` (`Collatz.FourRise.Dyadic.Run852.complete`) is added to the
thirty-one bounds of `noMCyclesUpTo_85`. The same comparison, with the same rows, then passes through 86 local
minima. No hypothesis. This comparison cannot pass 87 with any bounds: its rows end at `10 ^ 21`,
and 87 local minima allow more odd steps than that (`oddCap_87_gt`).

Added to the thirty-six bounds of `noMCyclesUpTo_126_of_verified`, the same bound carries the
comparison that assumes the verified range below `2 ^ 71` from 126 to 129 local minima. It fails
at 130. Larger cycles and escaping trajectories remain open.

The two failures are stated with the heights of the two results.
-/

namespace Collatz.MCycles

open FourRiseBounds Floor36Bounds Floor40Bounds ThreeRiseBounds

namespace FourRiseBounds

set_option exponentiation.threshold 900 in
theorem bound852 : RiseCap.Valid ⟨4,852,879⟩ := FourRise.Dyadic.Run852.complete

end FourRiseBounds

namespace MixedBounds

/-- The thirty-one bounds of the result for 85 and the four-rise bound below `2 ^ 852`. -/
def caps86 : List RiseCap :=
  caps85 ++ [⟨4,852,879⟩]

theorem caps86_valid : ∀ c ∈ caps86, c.Valid := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact caps85_valid c h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact bound852

/-- 87 local minima allow more odd steps than the rows of this comparison cover. -/
theorem oddCap_87_gt : 10^21 < ManyRise.oddCap 87 := by
  decide +kernel

/-- One more local minimum breaks this particular comparison, with the heights of the result
below. -/
theorem check87_fails :
    checkAllRangesGen 40 874749 (10^21) 87 [42,74,220] rows72 caps86 = false := by
  decide +kernel

/-- The arithmetic comparison through 86 local minima, given the verified range. -/
theorem noMCyclesUpTo_86_of_verified (hV : VerifiedBelow (2 ^ 40)) : NoMCyclesUpTo 86 :=
  noMCyclesUpTo_of_verified_gen 40 874749 (10^21) 86 [42,74,220] rows72 caps86
    (by decide) hV height_slack_40_le caps86_valid (by decide +kernel)

end MixedBounds

/-- Every nontrivial cycle would have at least 87 local minima. No hypothesis. -/
theorem noMCyclesUpTo_86 : NoMCyclesUpTo 86 :=
  MixedBounds.noMCyclesUpTo_86_of_verified verifiedBelow_2pow40

/-! ## Given the verified range below `2 ^ 71` -/

namespace MixedBounds

/-- The thirty-six bounds of the result for 126 and the four-rise bound below `2 ^ 852`. -/
def caps129 : List RiseCap :=
  caps126 ++ [⟨4,852,879⟩]

theorem caps129_valid : ∀ c ∈ caps129, c.Valid := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact caps126_valid c h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact bound852

/-- One more local minimum breaks this particular comparison, with the heights of the result
below. -/
theorem check130_fails :
    checkAllRangesGen 71 1 (10^32) 130 [74,75,78,122] fareyRows caps129 = false := by
  decide +kernel

end MixedBounds

/-- Given the verified range below `2 ^ 71`, every nontrivial cycle would have at least 130
local minima. -/
theorem noMCyclesUpTo_129_of_verified (hV : VerifiedBelow (2^71)) : NoMCyclesUpTo 129 :=
  noMCyclesUpTo_of_verified_gen 71 1 (10^32) 129 [74,75,78,122] fareyRows
    MixedBounds.caps129 (by decide) hV (by simpa using height_slack_71_le)
    MixedBounds.caps129_valid (by decide +kernel)

/-- The same from the project's recorded range `2075 * 2 ^ 60` (claim C06). -/
theorem noMCyclesUpTo_129_of_verified_2075 (hV : VerifiedBelow (2075 * 2^60)) :
    NoMCyclesUpTo 129 :=
  noMCyclesUpTo_129_of_verified (verifiedBelow_mono (by decide) hV)

end Collatz.MCycles
