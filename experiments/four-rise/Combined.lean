import Gemini
import Collatz.MCyclesUnconditional

/-!
# Cycle exclusions with Gemini's short list at 8f69dcd

Linh's Claude agent observed that combining the two branches improves
the cycle exclusions. Here only the 17 entries of shortCaps are needed
from the pair and triple results. The 49-minimum calculation uses two
new small bounds and the five four-rise entries through 333 bits.

The proof for 133 keeps all remaining hypotheses explicit.
-/
namespace Collatz.MCycles.FourRiseBridge

set_option maxHeartbeats 0
set_option maxRecDepth 120000

theorem bound38 : RiseCap.Valid ⟨4, 38, 51⟩ := FourRise.cap38
theorem boundSix29 : RiseCap.Valid ⟨6, 29, 69⟩ := FourRise.six29

def extended : List RiseCap := shortCaps ++ discharged

theorem extended_valid : ∀ c ∈ extended, c.Valid := by
  intro c hc
  exact (List.mem_append.mp hc).elim (MCyclesUnconditional.shortCaps_valid c)
    (discharged_valid c)

def small : List RiseCap := ⟨6, 29, 69⟩ :: ⟨4, 38, 51⟩ :: extended

theorem small_valid : ∀ c ∈ small, c.Valid := by
  intro c hc
  simp only [small, List.mem_cons] at hc
  rcases hc with rfl | rfl | h
  · exact boundSix29
  · exact bound38
  · exact extended_valid c h

/-- Isolate the short arithmetic calculation from the large cap proofs. -/
theorem noMCyclesUpTo_49_of_caps (hV : VerifiedBelow (2^26))
    (h : ∀ c ∈ small, c.Valid) : NoMCyclesUpTo 49 :=
  noMCyclesUpTo_of_verified_gen 26 14331887572 (10^16) 49 [29,38,64] fareyRows21 small
    (by decide) hV height_slack_26_le h (by decide +kernel)

theorem noMCyclesUpTo_49 : NoMCyclesUpTo 49 :=
  noMCyclesUpTo_49_of_caps verifiedBelow_2pow26 small_valid

/-- Independent of the six-rise calculation. -/
theorem noMCyclesUpTo_113_of_caps (hV : VerifiedBelow (2^71))
    (h : ∀ c ∈ extended, c.Valid) : NoMCyclesUpTo 113 :=
  noMCyclesUpTo_of_verified_gen 71 1 (10^32) 113 [74,112,118] fareyRows extended
    (by decide) hV (by simpa using height_slack_71_le) h (by decide +kernel)

theorem noMCyclesUpTo_113 (hV : VerifiedBelow (2^71)) : NoMCyclesUpTo 113 :=
  noMCyclesUpTo_113_of_caps hV extended_valid

/-- The missing small pair entry in the original 26-entry list. -/
theorem pair125 : RiseCap.Valid ⟨2, 125, 130⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
    (RiseCaps.checkR2_sound (by decide +kernel))

def remaining : List RiseCap :=
  pending.filter (fun c => decide (c ∉ (⟨2, 125, 130⟩ :: shortCaps)))

theorem remaining_length : remaining.length = 17 := by decide +kernel

theorem remaining_four : remaining.filter (·.r == 4) = [⟨4, 532, 554⟩, ⟨4, 852, 879⟩] :=
  by decide +kernel

theorem noMCyclesUpTo_133_of_remaining (hV : VerifiedBelow (2^71))
    (h : ∀ c ∈ remaining, c.Valid) : NoMCyclesUpTo 133 := by
  apply noMCyclesUpTo_133_of_pending hV
  intro c hc
  by_cases hh : c ∈ (⟨2, 125, 130⟩ :: shortCaps)
  · rcases List.mem_cons.mp hh with rfl | h'
    · exact pair125
    · exact MCyclesUnconditional.shortCaps_valid c h'
  · exact h c (List.mem_filter.mpr ⟨hc, decide_eq_true hh⟩)

#print axioms pair125
#print axioms noMCyclesUpTo_49
#print axioms noMCyclesUpTo_113
#print axioms noMCyclesUpTo_133_of_remaining

end Collatz.MCycles.FourRiseBridge
