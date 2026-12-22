import Collatz.FourRise.Size333.Boundary

namespace Collatz.FourRise.Dyadic.Run333

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (early top) count 333 batchSize 1 as earlyChecks

theorem cutoffs : Front 333 348 689 (top.get 689) := early_sound earlyChecks

/-- This subfamily of the 333-bit search has sharp maximum 348. -/
theorem sharpPrefix333 :
    (∀ x, x%2 = 1 → x < 2^333 → LongPrefix 333 x → steps 4 x ≤ 348) ∧
    (∃ x, x%2 = 1 ∧ x < 2^333 ∧ LongPrefix 333 x ∧ steps 4 x = 348) :=
  ⟨fun _ ho hx hp => cutoffs.bound (checkInv_sound inverse) (by decide) (by decide) ho hx hp,
    firstWinner, winner⟩

end Collatz.FourRise.Dyadic.Run333
