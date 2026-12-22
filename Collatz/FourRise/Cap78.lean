import Collatz.FourRise.Size78
import Collatz.FourRise.Verify

namespace Collatz.FourRise

/-- The sum over four successive odd runs is at most 91 for every odd input below 2^78. -/
theorem cap78 : Cap 78 91 :=
  search_sound (t := Size78.table) (r := 76)
    ⟨by decide, by decide, by decide, Size78.inv, Size78.keys⟩ Size78.square

end Collatz.FourRise
