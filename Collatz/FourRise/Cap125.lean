import Collatz.FourRise.Size125
import Collatz.FourRise.Verify

namespace Collatz.FourRise

/-- The sum over four successive odd runs is at most 144 for every odd input below 2^125. -/
theorem cap125 : Cap 125 144 :=
  search_sound (t := Size125.table) (r := 126)
    ⟨by decide, by decide, by decide, Size125.inv, Size125.keys⟩ Size125.square

end Collatz.FourRise
