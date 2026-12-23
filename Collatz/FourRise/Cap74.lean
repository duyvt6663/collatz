import Collatz.FourRise.Size74
import Collatz.FourRise.Verify

namespace Collatz.FourRise

/-- The sum over four successive odd runs is at most 89 for every odd input below 2^74. -/
theorem cap74 : Cap 74 89 :=
  search_sound (t := Size74.table) (r := 72)
    ⟨by decide, by decide, by decide, Size74.inv, Size74.keys⟩ Size74.square

end Collatz.FourRise
