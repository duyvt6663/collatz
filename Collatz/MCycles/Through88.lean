import Collatz.MCycles.Through86

/-!
# Excluding nontrivial cycles through 88 local minima

`noMCyclesUpTo_86` compares on rows that end at `10 ^ 21`, and 87 local minima allow more odd
steps than that (`oddCap_87_gt`). Here the same thirty-two bounds are compared on rows that reach
`10 ^ 24`: the rows of the earlier results, with the last one carried to its natural end, and
four more. The comparison then passes through 88 local minima. No hypothesis. It fails at 89 with
the heights used. Larger cycles and escaping trajectories remain open.

The rows reach the odd steps allowed by up to 101 local minima (`oddCap_101_le`).
-/

namespace Collatz.MCycles

open FourRiseBounds Floor36Bounds Floor40Bounds ThreeRiseBounds

namespace MixedBounds

/-- One hundred and one unimodular rows covering `1 ≤ K < 10^24`: the rows of `rows72` except
its last, that row carried to its natural end, and four more. -/
def rows24 : List FareyRow :=
  rows72.dropLast ++
  [ ⟨205632218873398596256, 7941964418702608664580, 12261796429850908150604,
      7736332199829210068325, 325919355854421968365, 205632218873398596256⟩,
    ⟨7941964418702608664581, 15678296618531818732905, 12261796429850908150604,
      7736332199829210068325, 12587715785705330118969, 7941964418702608664581⟩,
    ⟨15678296618531818732906, 23414628818361028801230, 12261796429850908150604,
      7736332199829210068325, 24849512215556238269573, 15678296618531818732906⟩,
    ⟨23414628818361028801231, 31150961018190238869555, 12261796429850908150604,
      7736332199829210068325, 37111308645407146420177, 23414628818361028801231⟩,
    ⟨31150961018190238869556, 999999999999999999999999, 2727782575569043909543559,
      1721039188200292347893905, 49373105075258054570781, 31150961018190238869556⟩ ]

/-- The rows reach the odd steps allowed by 101 local minima. -/
theorem oddCap_101_le : ManyRise.oddCap 101 ≤ 10^24 := by
  decide +kernel

/-- One more local minimum breaks this particular comparison, with the heights of the result
below. -/
theorem check89_fails :
    checkAllRangesGen 40 874749 (10^24) 89 [42,47,128] rows24 caps86 = false := by
  decide +kernel

/-- The arithmetic comparison through 88 local minima, given the verified range. -/
theorem noMCyclesUpTo_88_of_verified (hV : VerifiedBelow (2 ^ 40)) : NoMCyclesUpTo 88 :=
  noMCyclesUpTo_of_verified_gen 40 874749 (10^24) 88 [42,47,128] rows24 caps86
    (by decide) hV height_slack_40_le caps86_valid (by decide +kernel)

end MixedBounds

/-- Every nontrivial cycle would have at least 89 local minima. No hypothesis. -/
theorem noMCyclesUpTo_88 : NoMCyclesUpTo 88 :=
  MixedBounds.noMCyclesUpTo_88_of_verified verifiedBelow_2pow40

end Collatz.MCycles
