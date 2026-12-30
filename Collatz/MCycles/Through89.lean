import Collatz.MCycles.Through88
import Collatz.RiseSearch.Five44.Complete

/-!
# Excluding nontrivial cycles through 89 local minima

The thirty-two bounds of `noMCyclesUpTo_88` and one more: five consecutive rises from an odd start below
`2 ^ 44` have at most 63 odd steps (`Collatz.RiseSearch.Five44.bound`, a search checked by the kernel, see
`Collatz/RiseSearch.lean`). With it the comparison passes through 89 local minima. No hypothesis. It fails at
90 with the heights used. Larger cycles and escaping trajectories remain open.
-/

namespace Collatz.MCycles

open FourRiseBounds Floor36Bounds Floor40Bounds ThreeRiseBounds

namespace FiveRiseBounds

/-- Five consecutive rises from an odd start below `2 ^ 44` have at most 63 odd steps. -/
theorem five44 : RiseCap.Valid ⟨5,44,63⟩ := Collatz.RiseSearch.Five44.bound

/-- The bound is attained, so it is sharp. -/
theorem five44_attained : ∃ x : ℕ, x % 2 = 1 ∧ x < 2 ^ 44 ∧ Collatz.FourRise.steps 5 x = 63 :=
  ⟨4648800894975, by decide, by decide, Collatz.FourRise.exactSteps_sound (by decide +kernel)⟩

end FiveRiseBounds

namespace MixedBounds

/-- The thirty-two bounds of the result for 88 and the five-rise bound below `2 ^ 44`. -/
def caps89 : List RiseCap :=
  caps86 ++ [⟨5,44,63⟩]

theorem caps89_valid : ∀ c ∈ caps89, c.Valid := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact caps86_valid c h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact FiveRiseBounds.five44

/-- One more local minimum breaks this particular comparison, with the heights of the result
below. -/
theorem check90_fails :
    checkAllRangesGen 40 874749 (10^24) 90 [42,44,47,122] rows24 caps89 = false := by
  decide +kernel

/-- The arithmetic comparison through 89 local minima, given the verified range. -/
theorem noMCyclesUpTo_89_of_verified (hV : VerifiedBelow (2 ^ 40)) : NoMCyclesUpTo 89 :=
  noMCyclesUpTo_of_verified_gen 40 874749 (10^24) 89 [42,44,47,122] rows24 caps89
    (by decide) hV height_slack_40_le caps89_valid (by decide +kernel)

end MixedBounds

/-- Every nontrivial cycle would have at least 90 local minima. No hypothesis. -/
theorem noMCyclesUpTo_89 : NoMCyclesUpTo 89 :=
  MixedBounds.noMCyclesUpTo_89_of_verified verifiedBelow_2pow40

end Collatz.MCycles
