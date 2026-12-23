import Collatz.FourRise.Size333.Prefix333
import Collatz.FourRise.Size333.Scale1Proof
import Collatz.FourRise.Size333.Scale2Proof
import Collatz.FourRise.Size333.Scale4Proof
import Collatz.FourRise.Size333.Scale8Proof
import Collatz.FourRise.Size333.Scale16Proof
import Collatz.FourRise.Size333.Scale32Proof
import Collatz.FourRise.Size333.Scale64Proof
import Collatz.FourRise.Size333.Scale128Proof

namespace Collatz.FourRise.Dyadic.Run333

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

theorem complete : Cap 333 354 := by
  apply sound (P := 689) (k := 356) (u := top.get 689)
    (checkInv_sound inverse) (by decide) (by decide) (by decide) (cutoffs.mono (by decide))
  intro j hj
  have hj' : j < 8 := by
    by_contra! h
    have : (256 : ℕ) ≤ 2^j :=
      Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ j from h)
    omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Scale1.checked
  · exact Scale2.checked
  · exact Scale4.checked
  · exact Scale8.checked
  · exact Scale16.checked
  · exact Scale32.checked
  · exact Scale64.checked
  · exact Scale128.checked

end Collatz.FourRise.Dyadic.Run333
