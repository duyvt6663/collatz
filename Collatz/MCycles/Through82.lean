import Collatz.MCycles.Through78
import Collatz.RiseCapsR3

/-!
# Excluding nontrivial cycles through 82 local minima

`noMCyclesUpTo_78` uses the verified range below `2 ^ 40` and twenty-four rise bounds. Four
three-rise bounds (`Collatz.RiseCapsR3`: below `2 ^ 1371`, `2 ^ 2228`, `2 ^ 3499` and `2 ^ 5582`)
carry the same comparison, with the same rows, through 82 local minima. No hypothesis. It fails
at 83. Larger cycles and escaping trajectories remain open.
-/

namespace Collatz.MCycles

open FourRiseBounds Floor36Bounds Floor40Bounds

namespace ThreeRiseBounds

theorem triple1371 : RiseCap.Valid ⟨3,1371,1390⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsR3.riseCap_3_1371_1390

theorem triple2228 : RiseCap.Valid ⟨3,2228,2246⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsR3.riseCap_3_2228_2246

theorem triple3499 : RiseCap.Valid ⟨3,3499,3519⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsR3.riseCap_3_3499_3519

theorem triple5582 : RiseCap.Valid ⟨3,5582,5604⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsR3.riseCap_3_5582_5604

/-- The twenty-four bounds of the result for 78 and four three-rise bounds. -/
def caps82 : List RiseCap :=
  caps72 ++ [⟨3,1371,1390⟩, ⟨3,2228,2246⟩, ⟨3,3499,3519⟩, ⟨3,5582,5604⟩]

theorem caps82_valid : ∀ c ∈ caps82, c.Valid := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact caps72_valid c h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact triple1371
    · exact triple2228
    · exact triple3499
    · exact triple5582

/-- One more local minimum breaks this particular comparison. -/
theorem check83_fails :
    checkAllRangesGen 40 874749 (10^21) 83 [42,65,220] rows72 caps82 = false := by
  decide +kernel

/-- The same comparison at 83 fails with all the heights it allows, 41 to 220, at once. -/
theorem check83_fails_all_heights :
    checkAllRangesGen 40 874749 (10^21) 83 (List.range' 41 180) rows72 caps82 = false := by
  decide +kernel

/-- The arithmetic comparison through 82 local minima, given the verified range. -/
theorem noMCyclesUpTo_82_of_verified (hV : VerifiedBelow (2 ^ 40)) : NoMCyclesUpTo 82 :=
  noMCyclesUpTo_of_verified_gen 40 874749 (10^21) 82 [42,65,220] rows72 caps82
    (by decide) hV height_slack_40_le caps82_valid (by decide +kernel)

end ThreeRiseBounds

/-- Every nontrivial cycle would have at least 83 local minima. No hypothesis. -/
theorem noMCyclesUpTo_82 : NoMCyclesUpTo 82 :=
  ThreeRiseBounds.noMCyclesUpTo_82_of_verified verifiedBelow_2pow40

end Collatz.MCycles
