import Collatz.MCycles.FourRiseBounds
import Collatz.MCycles.Pair843
import Collatz.FourRise.Seven

/-!
# A 19-entry certificate for 51 local minima

The variable part consists of just three bounds. No three-rise entry
is used. The 26-bit verification is already available in this library.
-/
namespace Collatz.MCycles

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 900

namespace FourRiseBounds

def previous51 : List RiseCap :=
  [⟨2,1344,1352⟩, ⟨2,2164,2174⟩, ⟨2,3485,3494⟩, ⟨2,5613,5626⟩,
   ⟨2,9040,9054⟩, ⟨2,14558,14573⟩, ⟨2,23446,23458⟩, ⟨2,37763,37775⟩,
   ⟨2,60821,60836⟩, ⟨2,97951,97965⟩, ⟨2,151960,151978⟩,
   ⟨4,74,89⟩, ⟨4,125,144⟩, ⟨4,203,223⟩, ⟨4,333,354⟩, ⟨4,38,51⟩]

theorem previous51_valid : ∀ c ∈ previous51, c.Valid := by
  intro c hc
  simp only [previous51, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
      RiseCaps.riseCap_2_1344_1352
  · exact (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
      RiseCaps.riseCap_2_2164_2174
  · exact (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
      RiseCaps.riseCap_2_3485_3494
  · exact (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
      RiseCaps.riseCap_2_5613_5626
  · exact (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
      RiseCaps.riseCap_2_9040_9054
  · exact (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
      RiseCaps.riseCap_2_14558_14573
  · exact (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
      RiseCapsShort.riseCap_2_23446_23458
  · exact (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
      RiseCapsShort.riseCap_2_37763_37775
  · exact (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
      RiseCapsShort.riseCap_2_60821_60836
  · exact (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
      RiseCapsShort.riseCap_2_97951_97965
  · exact (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
      RiseCapsShort.riseCap_2_151960_151978
  · exact FourRise.cap74
  · exact FourRise.cap125
  · exact FourRise.cap203
  · exact FourRise.cap333
  · exact FourRise.cap38

def caps51 : List RiseCap :=
  previous51 ++ [⟨4,532,554⟩, ⟨2,843,851⟩, ⟨7,30,73⟩]

theorem shape51 : caps51.length = 19 ∧ ∀ c ∈ caps51, c.r ≠ 3 := by decide +kernel

end FourRiseBounds

open FourRiseBounds

/-- The arithmetic comparison isolated from all individual rise proofs. -/
theorem noMCyclesUpTo_51_of_caps (hV : VerifiedBelow (2^26))
    (h : ∀ c ∈ caps51, c.Valid) : NoMCyclesUpTo 51 :=
  noMCyclesUpTo_of_verified_gen 26 14331887572 (10^16) 51 [29,30,38,65] fareyRows21 caps51
    (by decide) hV height_slack_26_le h (by decide +kernel)

theorem noMCyclesUpTo_51_of_three_bounds (hf : RiseCap.Valid ⟨4,532,554⟩)
    (hp : RiseCap.Valid ⟨2,843,851⟩) (hs : RiseCap.Valid ⟨7,30,73⟩) :
    NoMCyclesUpTo 51 := by
  apply noMCyclesUpTo_51_of_caps verifiedBelow_2pow26
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact previous51_valid c h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hf
    · exact hp
    · exact hs

/-- All inputs except the 532-bit four-rise bound have been discharged. -/
theorem noMCyclesUpTo_51_of_532 (hf : RiseCap.Valid ⟨4,532,554⟩) : NoMCyclesUpTo 51 :=
  noMCyclesUpTo_51_of_three_bounds hf pair843 FourRise.seven30

/-- One extra odd step breaks this particular numerical comparison. -/
theorem FourRiseBounds.seven74_fails :
    checkAllRangesGen 26 14331887572 (10^16) 51 [29,30,38,65] fareyRows21
      (previous51 ++ [⟨4,532,554⟩, ⟨2,843,851⟩, ⟨7,30,74⟩]) = false := by decide +kernel

end Collatz.MCycles
