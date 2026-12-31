import Collatz.MCycles.ManyTail
import Collatz.MCycles.FourValleys
import Collatz.MCycles.Certificate
import Collatz.MCyclesUnconditional
import Collatz.MCycles.Through51
import Collatz.MCycles.Through68
import Collatz.MCycles.Through71
import Collatz.MCycles.Through72
import Collatz.MCycles.Through78
import Collatz.MCycles.Through82
import Collatz.MCycles.Through83
import Collatz.MCycles.Through84
import Collatz.MCycles.Through85
import Collatz.MCycles.Through86
import Collatz.MCycles.Through88
import Collatz.MCycles.Through89
import Collatz.MCycles.Through93

/-!
# Multi-minimum shortcut cycles (`IsMCycle` / `NoMCyclesUpTo`)

The main results include
- **Unconditional exclusion through 93 local minima**
  (`Collatz.MCycles.noMCyclesUpTo_93`), comparing the thirty-three bounds of the 89 result above the
  verified range below $2^{43}$ (`Collatz.Floor43.verifiedBelow_2pow43`). The packed sieve extends the
  range below $2^{40}$ one binary order at a time (`Collatz/PackedCoverFrom.lean`): each step takes
  the range below it as a hypothesis and needs no run for the members below it.
- **Unconditional exclusion through 89 local minima**
  (`Collatz.MCycles.noMCyclesUpTo_89`), adding to the thirty-two bounds of the 88 result a bound
  on five consecutive rises: from an odd start below $2^{44}$ they have at most 63 odd steps
  (`Collatz.RiseSearch.Five44.bound`, by the search of `Collatz/RiseSearch.lean`, which bounds
  any number of consecutive rises and is checked by the kernel).
- **Unconditional exclusion through 88 local minima**
  (`Collatz.MCycles.noMCyclesUpTo_88`), adding the four-rise bound below $2^{852}$
  (`Collatz.FourRise.Dyadic.Run852.complete`, at most 879 odd steps) to the comparison of the
  85 result, which gives 86 (`Collatz.MCycles.noMCyclesUpTo_86`), and then comparing the same
  thirty-two bounds on rows that reach $10^{24}$.
  Given the verified range below $2^{71}$ the four-rise bound gives 129 in place of 126
  (`Collatz.MCycles.noMCyclesUpTo_129_of_verified`).
- **Unconditional exclusion through 85 local minima**
  (`Collatz.MCycles.noMCyclesUpTo_85`), adding three more three-rise bounds
  (`Collatz.RiseCapsR3.Cap8903`, `Cap14197` and `Cap22633`, of 8,903, 14,197 and 22,633 bits)
  to the comparison of the 82 result, one local minimum for each bound
  (`Collatz.MCycles.noMCyclesUpTo_83`, `Collatz.MCycles.noMCyclesUpTo_84`).
  Given the verified range below $2^{71}$ the same three bounds give 124, 125 and 126 in place
  of 123 (`Collatz.MCycles.noMCyclesUpTo_124_of_verified`,
  `Collatz.MCycles.noMCyclesUpTo_125_of_verified`,
  `Collatz.MCycles.noMCyclesUpTo_126_of_verified`).
- **Unconditional exclusion through 82 local minima**
  (`Collatz.MCycles.noMCyclesUpTo_82`), adding four three-rise bounds
  (`Collatz.RiseCapsR3`, from 1,371 to 5,582 bits) to the comparison of the 78 result.
  Given the verified range below $2^{71}$ the same four bounds give 123 in place of 119
  (`Collatz.MCycles.noMCyclesUpTo_123_of_verified`).
- **Unconditional exclusion through 78 local minima**
  (`Collatz.MCycles.noMCyclesUpTo_78`), combining verification below $2^{40}$ by the
  packed sieve (`Collatz.Floor40`) with the twenty-four rise bounds of the 72 result.
- **Unconditional exclusion through 72 local minima**
  (`Collatz.MCycles.noMCyclesUpTo_72`), combining verification below $2^{36}$ by the
  packed sieve (`Collatz.Floor36`) with twenty-four rise bounds: the eighteen two- and
  four-rise bounds of the 51 result, five high-bit two-rise bounds
  (`Collatz.RiseCapsHighR2`) and the four-rise bound below $2^{42}$. With the eighteen alone
  the count is 68 (`Collatz.MCycles.noMCyclesUpTo_68`), and with the five two-rise bounds
  added it is 71 (`Collatz.MCycles.noMCyclesUpTo_71`).
- **Unconditional exclusion through 51 local minima**
  (`Collatz.MCycles.noMCyclesUpTo_51`), combining verification below
  $2^{26}$ with two-, four- and seven-rise bounds.
- **Exclusion through 119 local minima given verification below $2^{71}$**
  (`Collatz.MCycles.noMCyclesUpTo_119_of_verified`, extending `noMCyclesUpTo_115_of_verified`),
  using five high-bit two-rise caps (`247,533` through `1,600,000` bits) that shrink
  `outstanding133` from 16 remaining bounds down to 11.
- **Unconditional Rhin + Hanson + ResidueSieve (`2 ^ 26`) exclusion through `m ≤ 42`**
  (`Collatz.MCycles.noMCyclesUpTo_42` and `Collatz.MCycles.noMCyclesUpTo_39` using
  kernel-certified multi-rise caps, and zero-table `Collatz.MCycles.noMCyclesUpTo_21`,
  `Collatz.MCycles.noMCyclesUpTo_20`, `Collatz.MCycles.noMCyclesUpTo_18`, plus
  `ManyRise.up_to_thirteen` as `Collatz.MCycles.noMCyclesUpTo_13`), together with the
  exact finite-test characterizations (`ManyFinite`) and individual trajectory
  consequences (`ManyTail`, `FourValleys`).
- **Reusable single-floor and parameterized rank-cut bridges**
  (`Collatz.MCycles.noMCyclesUpTo_of_verifiedBelow` and
  `Collatz.MCycles.noMCyclesUpTo_of_verified_gen`), instantiated at `M = 17`
  (`VerifiedBelow (2 ^ 23)`) and `M = 26` (`VerifiedBelow (2 ^ 29)`).
- **Hercher 2023 (`m ≤ 91`) with zero search tables**
  (`Collatz.MCycles.noMCyclesUpTo_91_of_verified_2pow71` and
  `Collatz.MCycles.noMCyclesUpTo_91_of_verified_2075`), proved via run-grouped
  logarithmic bounds, single-rise log-height growth, and the rank-cut arc-splitting
  lemma across 6 Farey intervals on `[1, 10^32)` plus the unconditional Rhin ceiling.
- **Claim C07 (`m ≤ 111`) with zero cap hypotheses, plus modular `r ≤ 4` hooks (`m ≤ 133`)**
  (`Collatz.MCycles.noMCyclesUpTo_111_of_verified`,
  `Collatz.MCycles.noMCyclesUpTo_111_of_verified_2075`,
  `Collatz.MCycles.noMCyclesUpTo_of_verified_2pow71_caps`,
  `Collatz.MCycles.noMCyclesUpTo_111_of_shortCaps`,
  `Collatz.MCycles.noMCyclesUpTo_133_of_extendedCaps26`, and
  `Collatz.MCycles.noMCyclesUpTo_133_of_extendedCaps31`).
-/

namespace Collatz
namespace MCycles

/-- Unconditional exclusion of nontrivial `m`-cycles for `m ≤ 13` (no `VerifiedBelow`
hypothesis required). -/
theorem noMCyclesUpTo_13 : NoMCyclesUpTo 13 :=
  ManyRise.up_to_thirteen

end MCycles
end Collatz
