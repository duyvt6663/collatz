import Collatz.FourRise.Size532.Fall7Keys
import Collatz.FourRise.Size532.Fall7Part01
import Collatz.FourRise.Size532.Fall7Part02
import Collatz.FourRise.Size532.Fall7Part03
import Collatz.FourRise.Size532.Fall7Part04
import Collatz.FourRise.Size532.Fall7Part05
import Collatz.FourRise.Size532.Fall7Part06
import Collatz.FourRise.Size532.Fall7Part07
import Collatz.FourRise.Size532.Fall7Part08
import Collatz.FourRise.Size532.Fall7Part09

namespace Collatz.FourRise.Dyadic.Run532.Fall7

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 1200
set_option Elab.async false

theorem coverage :
    Slice.Done (Windows.grid table 532 554 1088 556 7 23 5 3 528) 0 (Windows.volume 532 5 23) := by
  have h := part1
  have h := h.append part2
  have h := h.append part3
  have h := h.append part4
  have h := h.append part5
  have h := h.append part6
  have h := h.append part7
  have h := h.append part8
  have h := h.append part9
  exact h

theorem limits : Windows.Limits 532 556 7 5 3 :=
  ⟨by decide, by decide, by decide +kernel, by decide⟩

theorem checked : Windows.Band 532 554 1088 556 7 23 5 3 (top.get 1088) :=
  Windows.finish (t := table) (r := 528) (by decide) (by decide) (by decide) directory coverage

end Collatz.FourRise.Dyadic.Run532.Fall7
