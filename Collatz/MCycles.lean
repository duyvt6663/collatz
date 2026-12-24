import Collatz.MCycles.ManyTail
import Collatz.MCycles.FourValleys
import Collatz.MCycles.Certificate
import Collatz.MCyclesUnconditional
import Collatz.MCycles.Through51
import Collatz.MCycles.Through67

/-!
# Multi-minimum shortcut cycles (`IsMCycle` / `NoMCyclesUpTo`)

The main results include
- **Unconditional exclusion through 67 local minima**
  (`Collatz.MCycles.noMCyclesUpTo_67`, extending `Collatz.MCycles.noMCyclesUpTo_51`),
  combining verification below $2^{26}$ with kernel-certified multi-rise bounds through
  `twentyFour30` (`⟨24, 30, 101⟩`) and `eleven34` (`⟨11, 34, 87⟩`).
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
