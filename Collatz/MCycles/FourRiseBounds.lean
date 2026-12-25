import Collatz.FourRise
import Collatz.MCyclesUnconditional

/-!
# Cycle exclusions from the four-rise library

Combine the short list in the cycle calculation with the proved four-rise
entries through 333 bits. The unconditional calculation also uses two
small bounds. Separate the numerical comparison from its inputs so that
each part can be audited independently.
-/
namespace Collatz.MCycles

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 900

namespace FourRiseBounds

def through333 : List RiseCap :=
  [⟨4,74,89⟩, ⟨4,78,91⟩, ⟨4,125,144⟩, ⟨4,203,223⟩, ⟨4,333,354⟩]

theorem through333_valid : ∀ c ∈ through333, c.Valid := by
  intro c hc
  simp only [through333, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact FourRise.cap74
  · exact FourRise.cap78
  · exact FourRise.cap125
  · exact FourRise.cap203
  · exact FourRise.cap333

def caps113 := shortCaps ++ through333

theorem caps113_valid : ∀ c ∈ caps113, c.Valid := by
  intro c hc
  exact (List.mem_append.mp hc).elim (MCyclesUnconditional.shortCaps_valid c)
    (through333_valid c)

def caps49 : List RiseCap := ⟨6,29,69⟩ :: ⟨4,38,51⟩ :: caps113

theorem caps49_valid : ∀ c ∈ caps49, c.Valid := by
  intro c hc
  simp only [caps49, List.mem_cons] at hc
  rcases hc with rfl | rfl | h
  · exact FourRise.six29
  · exact FourRise.cap38
  · exact caps113_valid c h

end FourRiseBounds

open FourRiseBounds

theorem noMCyclesUpTo_49_of_caps (hV : VerifiedBelow (2^26))
    (h : ∀ c ∈ caps49, c.Valid) : NoMCyclesUpTo 49 :=
  noMCyclesUpTo_of_verified_gen 26 14331887572 (10^16) 49 [29,38,64] fareyRows21 caps49
    (by decide) hV height_slack_26_le h (by decide +kernel)

theorem noMCyclesUpTo_49 : NoMCyclesUpTo 49 :=
  noMCyclesUpTo_49_of_caps verifiedBelow_2pow26 caps49_valid

theorem noMCyclesUpTo_113_of_verified (hV : VerifiedBelow (2^71)) : NoMCyclesUpTo 113 :=
  noMCyclesUpTo_of_verified_gen 71 1 (10^32) 113 [74,112,118] fareyRows caps113
    (by decide) hV (by simpa using height_slack_71_le) caps113_valid (by decide +kernel)

end Collatz.MCycles
