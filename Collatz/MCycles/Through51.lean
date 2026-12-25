import Collatz.MCycles.Certificate51
import Collatz.RiseCapsHighR2

/-!
# Excluding nontrivial cycles through 51 local minima and shrinking `outstanding133`

The unconditional result uses only the verified floor at 26 bits.
The higher-minimum applications take `VerifiedBelow (2^71)` explicitly.
Five high-bit two-rise caps (`247,533` through `1,600,000` bits) certified in
`Collatz.RiseCapsHighR2` shrink `outstanding133` from 16 entries down to 11
(leaving only 2 two-rise caps above 2.5M bits, 8 three-rise caps, and `⟨4,852,879⟩`).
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

theorem pair247533 : RiseCap.Valid ⟨2,247533,247549⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
    RiseCapsHighR2.riseCap_2_247533_247549

theorem pair384012 : RiseCap.Valid ⟨2,384012,384028⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
    RiseCapsHighR2.riseCap_2_384012_384028

theorem pair647476 : RiseCap.Valid ⟨2,647476,647493⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
    RiseCapsHighR2.riseCap_2_647476_647493

theorem pair1039710 : RiseCap.Valid ⟨2,1039710,1039730⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
    RiseCapsHighR2.riseCap_2_1039710_1039730

theorem pair1600000 : RiseCap.Valid ⟨2,1600000,1600019⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
    RiseCapsHighR2.riseCap_2_1600000_1600019

def caps115 : List RiseCap := ⟨2,125,130⟩ :: ⟨4,532,554⟩ :: caps113

theorem caps115_valid : ∀ c ∈ caps115, c.Valid := by
  intro c hc
  simp only [caps115, List.mem_cons] at hc
  rcases hc with rfl | rfl | h
  · exact pair125
  · exact bound532
  · exact caps113_valid c h

def provedHighR2Caps : List RiseCap :=
  [⟨2,247533,247549⟩, ⟨2,384012,384028⟩, ⟨2,647476,647493⟩,
   ⟨2,1039710,1039730⟩, ⟨2,1600000,1600019⟩]

theorem provedHighR2Caps_valid : ∀ c ∈ provedHighR2Caps, c.Valid := by
  intro c hc
  simp only [provedHighR2Caps, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact pair247533
  · exact pair384012
  · exact pair647476
  · exact pair1039710
  · exact pair1600000

def provedCaps133 : List RiseCap := provedHighR2Caps ++ caps115

theorem provedCaps133_valid : ∀ c ∈ provedCaps133, c.Valid := by
  intro c hc
  exact (List.mem_append.mp hc).elim (provedHighR2Caps_valid c) (caps115_valid c)

/-- Remaining entries missing from the 133-minimum calculation (shrunk from 16 to 11). -/
def outstanding133 : List RiseCap :=
  extendedCaps26.filter (fun c => decide (c ∉ provedCaps133))

theorem shape133 : outstanding133.length = 11 ∧
    outstanding133.filter (·.r == 2) = [⟨2,2540000,2540021⟩, ⟨2,5888465,5888484⟩] ∧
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

theorem noMCyclesUpTo_119_of_caps (hV : VerifiedBelow (2^71))
    (h : ∀ c ∈ provedCaps133, c.Valid) : NoMCyclesUpTo 119 :=
  noMCyclesUpTo_of_verified_gen 71 1 (10^32) 119 [74,75,78,81,105,119,120,140,190,220]
    fareyRows provedCaps133 (by decide) hV (by simpa using height_slack_71_le) h (by decide +kernel)

theorem noMCyclesUpTo_119_of_verified (hV : VerifiedBelow (2^71)) : NoMCyclesUpTo 119 :=
  noMCyclesUpTo_119_of_caps hV provedCaps133_valid

theorem noMCyclesUpTo_119_of_verified_2075 (hV : VerifiedBelow (2075 * 2^60)) :
    NoMCyclesUpTo 119 :=
  noMCyclesUpTo_119_of_verified (verifiedBelow_mono (by decide) hV)

theorem noMCyclesUpTo_133_of_outstanding (hV : VerifiedBelow (2^71))
    (h : ∀ c ∈ outstanding133, c.Valid) : NoMCyclesUpTo 133 := by
  apply noMCyclesUpTo_133_of_extendedCaps26 hV
  intro c hc
  by_cases hh : c ∈ provedCaps133
  · exact provedCaps133_valid c hh
  · exact h c (List.mem_filter.mpr ⟨hc, decide_eq_true hh⟩)

end Collatz.MCycles
