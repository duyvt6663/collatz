import Collatz.FourRise.Size532.Fall2Keys
import Collatz.FourRise.Size532.Fall2Part01
import Collatz.FourRise.Size532.Fall2Part02
import Collatz.FourRise.Size532.Fall2Part03
import Collatz.FourRise.Size532.Fall2Part04
import Collatz.FourRise.Size532.Fall2Part05

namespace Collatz.FourRise.Dyadic.Run532.Fall2

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 1200
set_option Elab.async false

theorem coverage :
    Slice.Done (Windows.grid table 532 554 1088 556 2 7 1 1 532) 0 (Windows.volume 532 1 7) := by
  have h := part1
  have h := h.append part2
  have h := h.append part3
  have h := h.append part4
  have h := h.append part5
  exact h

theorem limits : Windows.Limits 532 556 2 1 1 :=
  ⟨by decide, by decide, by decide +kernel, by decide⟩

theorem checked : Windows.Band 532 554 1088 556 2 7 1 1 (top.get 1088) :=
  Windows.finish (t := table) (r := 532) (by decide) (by decide) (by decide) directory coverage

end Collatz.FourRise.Dyadic.Run532.Fall2
