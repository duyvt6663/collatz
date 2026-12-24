import Collatz.MCycles.Through51
import Collatz.MCycles.Floor36

/-!
# Excluding nontrivial cycles through 68 local minima

The eighteen rise bounds used by `noMCyclesUpTo_68_of_caps36` are all proved in the library:
sixteen are cited in `FourRiseBounds.previous51_valid`, and the other two are the four-rise bound
below `2 ^ 532` and the two-rise bound below `2 ^ 843`. With the verified range below `2 ^ 36`
this gives the result with no hypothesis. Larger cycles and escaping trajectories remain open.
-/

namespace Collatz.MCycles

open FourRiseBounds Floor36Bounds

namespace Floor36Bounds

theorem caps68_eq : caps68 = previous51 ++ [⟨4,532,554⟩, ⟨2,843,851⟩] := by decide

theorem caps68_valid : ∀ c ∈ caps68, c.Valid := by
  intro c hc
  rw [caps68_eq] at hc
  rcases List.mem_append.mp hc with h | h
  · exact previous51_valid c h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact bound532
    · exact pair843

end Floor36Bounds

/-- Every nontrivial cycle would have at least 69 local minima. No hypothesis. -/
theorem noMCyclesUpTo_68 : NoMCyclesUpTo 68 :=
  noMCyclesUpTo_68_of_caps36 caps68_valid

end Collatz.MCycles
