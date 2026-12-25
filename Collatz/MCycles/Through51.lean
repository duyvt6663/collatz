import Collatz.MCycles.Certificate51

/-!
# Excluding nontrivial cycles through 51 local minima

The unconditional result uses only the verified floor at 26 bits.
The last two applications have an explicit higher verification
hypothesis. The statement for 133 also requires additional rise bounds.
-/
namespace Collatz.MCycles

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 900
set_option Elab.async false

namespace FourRiseBounds

theorem bound532 : RiseCap.Valid ⟨4,532,554⟩ := FourRise.cap532

theorem pair125 : RiseCap.Valid ⟨2,125,130⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
    (RiseCaps.checkR2_sound (by decide +kernel))

def caps115 : List RiseCap := ⟨2,125,130⟩ :: ⟨4,532,554⟩ :: caps113

theorem caps115_valid : ∀ c ∈ caps115, c.Valid := by
  intro c hc
  simp only [caps115, List.mem_cons] at hc
  rcases hc with rfl | rfl | h
  · exact pair125
  · exact bound532
  · exact caps113_valid c h

/-- Count only entries missing from this particular 133-minimum calculation. -/
def outstanding133 : List RiseCap :=
  extendedCaps26.filter (fun c => decide (c ∉ caps115))

theorem shape133 : outstanding133.length = 16 ∧
    (outstanding133.filter (·.r == 2)).length = 7 ∧
    (outstanding133.filter (·.r == 3)).length = 8 ∧
    outstanding133.filter (·.r == 4) = [⟨4,852,879⟩] := by decide +kernel

end FourRiseBounds

open FourRiseBounds

/-- Every nontrivial cycle would have at least 52 local minima. -/
theorem noMCyclesUpTo_51 : NoMCyclesUpTo 51 :=
  noMCyclesUpTo_51_of_532 bound532

theorem noMCyclesUpTo_115_of_caps (hV : VerifiedBelow (2^71))
    (h : ∀ c ∈ caps115, c.Valid) : NoMCyclesUpTo 115 :=
  noMCyclesUpTo_of_verified_gen 71 1 (10^32) 115 [74,75,105,119] fareyRows caps115
    (by decide) hV (by simpa using height_slack_71_le) h (by decide +kernel)

theorem noMCyclesUpTo_115_of_verified (hV : VerifiedBelow (2^71)) : NoMCyclesUpTo 115 :=
  noMCyclesUpTo_115_of_caps hV caps115_valid

theorem noMCyclesUpTo_133_of_outstanding (hV : VerifiedBelow (2^71))
    (h : ∀ c ∈ outstanding133, c.Valid) : NoMCyclesUpTo 133 := by
  apply noMCyclesUpTo_133_of_extendedCaps26 hV
  intro c hc
  by_cases hh : c ∈ caps115
  · exact caps115_valid c hh
  · exact h c (List.mem_filter.mpr ⟨hc, decide_eq_true hh⟩)

end Collatz.MCycles
