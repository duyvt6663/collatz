import Collatz.FourRise.Cap74
import Collatz.FourRise.Cap78
import Collatz.FourRise.Cap125
import Collatz.FourRise.Cap203
import Collatz.FourRise.Five
import Collatz.FourRise.Six
import Collatz.FourRise.DyadicSearch
import Collatz.FourRise.StreamSound
import Collatz.FourRise.Size333.Complete
import Collatz.FourRise.Size532.Complete
import Collatz.FourRise.Witnesses

/-!
# Exact four-rise maxima

The upper and lower bounds are independent. Each upper bound quantifies
over all odd inputs in the given range. Each lower bound exhibits a
specific input. Neither uses a conjecture about convergence or cycles.
-/
namespace Collatz.FourRise

theorem cap333 : Cap 333 354 := Dyadic.Run333.complete
theorem cap532 : Cap 532 554 := Dyadic.Run532.complete

theorem sharp74 : Cap 74 89 ∧ Attained 74 89 := ⟨cap74, attained74⟩
theorem sharp78 : Cap 78 91 ∧ Attained 78 91 := ⟨cap78, attained78⟩
theorem sharp125 : Cap 125 144 ∧ Attained 125 144 := ⟨cap125, attained125⟩
theorem sharp203 : Cap 203 223 ∧ Attained 203 223 := ⟨cap203, attained203⟩
theorem sharp333 : Cap 333 354 ∧ Attained 333 354 := ⟨cap333, attained333⟩
theorem sharp532 : Cap 532 554 ∧ Attained 532 554 := ⟨cap532, attained532⟩

end Collatz.FourRise
