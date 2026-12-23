import Collatz.FourRise.Size532.Early1
import Collatz.FourRise.Size532.Early2
import Collatz.FourRise.Size532.Early3
import Collatz.FourRise.Size532.Early4
import Collatz.FourRise.Size532.Early5

namespace Collatz.FourRise.Dyadic.Run532

set_option exponentiation.threshold 1100
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

theorem earlyChecks : Slice.Done (early top) 0 532 :=
  (((early1.append early2).append early3).append early4).append early5

theorem cutoffs : Front 532 548 1088 (top.get 1088) := early_sound earlyChecks

/-- This subfamily of the 532-bit search has sharp maximum 548. -/
theorem sharpPrefix532 :
    (∀ x, x%2 = 1 → x < 2^532 → LongPrefix 532 x → steps 4 x ≤ 548) ∧
    (∃ x, x%2 = 1 ∧ x < 2^532 ∧ LongPrefix 532 x ∧ steps 4 x = 548) :=
  ⟨fun _ ho hx hp => cutoffs.bound (checkInv_sound inverse) (by decide) (by decide) ho hx hp,
    firstWinner, winner⟩

end Collatz.FourRise.Dyadic.Run532
