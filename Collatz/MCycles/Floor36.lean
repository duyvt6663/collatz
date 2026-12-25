import Collatz.MCycles.Certificate
import Collatz.Floor36.Cover

/-!
# Cycle exclusion from the verified range below `2 ^ 36`

`verifiedBelow_2pow36` (proved in `Collatz.Floor36.Cover` with the packed sieve of
`Collatz.PackedCover`) is fed to the grouped certificate `noMCyclesUpTo_of_verified_gen`. With
the eighteen rise bounds of the certificate for 51 local minima other than its seven-rise entry,
the comparison passes through 68 local minima and fails at 69. No bound on many rises of small
starts is needed, because no local minimum of a cycle lies below `2 ^ 36`.

The statement here takes the rise bounds as a hypothesis, so this file depends only on the
general certificate. `Collatz.MCycles.Through68` discharges them.
-/

namespace Collatz.MCycles

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 900

/-- Every positive integer below `2 ^ 36` reaches one. No hypothesis. -/
theorem verifiedBelow_2pow36 : VerifiedBelow (2 ^ 36) :=
  Collatz.Floor36.verifiedBelow_2pow36

/-- Outward slack per leg above `2^36`: `log₂(1 + (2/3) / 2^36) ≤ 13995984 / 10^18`. -/
theorem height_slack_36_le :
    Real.log (1 + (2 / 3 : ℝ) / 2 ^ 36) / Real.log 2 ≤ 13995984 / 10 ^ 18 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_div_iff₀ hl2 (by positivity)]
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (2 / 3 : ℝ) / 2 ^ 36)
  have h2 := Collatz.Cycles.log_two_gt
  have h3 : ((2 / 3 : ℝ) / 2 ^ 36) * 10 ^ 18 ≤
      13995984 * ((69314718055994530941723212145817 : ℝ) / 10 ^ 32) := by
    norm_num
  linarith

namespace Floor36Bounds

/-- Nine unimodular rows covering `1 ≤ K < 10^18`. -/
def rows68 : List FareyRow :=
  [ ⟨1, 10781273, 16785921, 10590737, 301994, 190537⟩,
    ⟨10781274, 118212939, 85137581, 53715833, 102225496, 64497107⟩,
    ⟨118212940, 171928772, 85137581, 53715833, 187363077, 118212940⟩,
    ⟨171928773, 397573378, 357638239, 225644606, 272500658, 171928773⟩,
    ⟨397573379, 6586818669, 9809721694, 6189245291, 630138897, 397573379⟩,
    ⟨6586818670, 72057431990, 103768467013, 65470613321, 10439860591, 6586818670⟩,
    ⟨72057431991, 137528045311, 103768467013, 65470613321, 114208327604, 72057431991⟩,
    ⟨137528045312, 3149971404835, 1193652440098, 753110839881, 3798934114911, 2396860564955⟩,
    ⟨3149971404836, 999999999999999999, 6724555128221608268, 4242721909926539673,
      630118245525664765, 397560349370386783⟩ ]

/-- Eleven two-rise and seven four-rise bounds: the entries of the certificate for 51 local
minima without its seven-rise entry. -/
def caps68 : List RiseCap :=
  [⟨2,1344,1352⟩, ⟨2,2164,2174⟩, ⟨2,3485,3494⟩, ⟨2,5613,5626⟩,
   ⟨2,9040,9054⟩, ⟨2,14558,14573⟩, ⟨2,23446,23458⟩, ⟨2,37763,37775⟩,
   ⟨2,60821,60836⟩, ⟨2,97951,97965⟩, ⟨2,151960,151978⟩,
   ⟨4,74,89⟩, ⟨4,125,144⟩, ⟨4,203,223⟩, ⟨4,333,354⟩, ⟨4,38,51⟩,
   ⟨4,532,554⟩, ⟨2,843,851⟩]

/-- One more local minimum breaks this particular comparison. -/
theorem check69_fails :
    checkAllRangesGen 36 13995984 (10^18) 69 [38,41,110] rows68 caps68 = false := by
  decide +kernel

end Floor36Bounds

open Floor36Bounds

/-- The arithmetic comparison through 68 local minima, isolated from the rise proofs. -/
theorem noMCyclesUpTo_68_of_caps36 (h : ∀ c ∈ caps68, c.Valid) : NoMCyclesUpTo 68 :=
  noMCyclesUpTo_of_verified_gen 36 13995984 (10^18) 68 [38,41,110] rows68 caps68
    (by decide) verifiedBelow_2pow36 height_slack_36_le h (by decide +kernel)

end Collatz.MCycles
