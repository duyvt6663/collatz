import Collatz.FourRise.Size852.Early1
import Collatz.FourRise.Size852.Early2
import Collatz.FourRise.Size852.Early3
import Collatz.FourRise.Size852.Early4
import Collatz.FourRise.Size852.Early5
import Collatz.FourRise.Size852.Early6
import Collatz.FourRise.Size852.Early7
import Collatz.FourRise.Size852.Early8
import Collatz.FourRise.Size852.Early9
import Collatz.FourRise.Size852.Early10
import Collatz.FourRise.Size852.Early11
import Collatz.FourRise.Size852.Early12
import Collatz.FourRise.Size852.Early13
import Collatz.FourRise.Size852.Early14
import Collatz.FourRise.Size852.Early15
import Collatz.FourRise.Size852.Early16
import Collatz.FourRise.Size852.Early17
import Collatz.FourRise.Size852.Early18
import Collatz.FourRise.Size852.Early19
import Collatz.FourRise.Size852.Early20

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

theorem earlyChecks : Slice.Done (early top) 0 852 :=
  (((((((((((((((((((early1.append early2).append early3).append early4).append early5).append early6).append early7).append early8).append early9).append early10).append early11).append early12).append early13).append early14).append early15).append early16).append early17).append early18).append early19).append early20)

theorem cutoffs : Front 852 870 1733 (top.get 1733) := early_sound earlyChecks

theorem sharpPrefix852 :
    (∀ x, x % 2 = 1 → x < 2 ^ 852 → LongPrefix 852 x → steps 4 x ≤ 870) ∧
    (∃ x, x % 2 = 1 ∧ x < 2 ^ 852 ∧ LongPrefix 852 x ∧ steps 4 x = 870) :=
  ⟨fun _ ho hx hp => cutoffs.bound (checkInv_sound inverse) (by decide) (by decide) ho hx hp,
    firstWinner, winner⟩

end Collatz.FourRise.Dyadic.Run852
