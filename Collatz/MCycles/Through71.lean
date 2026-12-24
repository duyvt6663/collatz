import Collatz.MCycles.Through68

/-!
# Excluding nontrivial cycles through 71 local minima

`noMCyclesUpTo_68` uses the verified range below `2 ^ 36` and eighteen rise bounds. Five more
two-rise bounds, for starts below `2 ^ 247533`, `2 ^ 384012`, `2 ^ 647476`, `2 ^ 1039710` and
`2 ^ 1600000` (`Collatz.RiseCapsHighR2`, cited as `FourRiseBounds.provedHighR2Caps_valid`), carry
the same comparison through 71 local minima. No hypothesis. With these twenty-three bounds the
comparison fails at 72. Larger cycles and escaping trajectories remain open.
-/

namespace Collatz.MCycles

open FourRiseBounds Floor36Bounds

namespace Floor36Bounds

/-- The eighteen bounds of the result for 68 and the five high two-rise bounds. -/
def caps71 : List RiseCap := caps68 ++ provedHighR2Caps

theorem caps71_valid : ∀ c ∈ caps71, c.Valid := fun c hc =>
  (List.mem_append.mp hc).elim (caps68_valid c) (provedHighR2Caps_valid c)

/-- One more local minimum breaks this particular comparison. -/
theorem check72_fails :
    checkAllRangesGen 36 13995984 (10^18) 72 [38,41,110] rows68 caps71 = false := by
  decide +kernel

end Floor36Bounds

/-- Every nontrivial cycle would have at least 72 local minima. No hypothesis. -/
theorem noMCyclesUpTo_71 : NoMCyclesUpTo 71 :=
  noMCyclesUpTo_of_verified_gen 36 13995984 (10^18) 71 [38,41,110] rows68 caps71
    (by decide) verifiedBelow_2pow36 height_slack_36_le caps71_valid (by decide +kernel)

end Collatz.MCycles
