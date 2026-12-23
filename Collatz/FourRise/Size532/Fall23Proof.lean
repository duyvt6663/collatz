import Collatz.FourRise.Size532.Fall23Keys
import Collatz.FourRise.Size532.Fall23Part01
import Collatz.FourRise.Size532.Fall23Part02
import Collatz.FourRise.Size532.Fall23Part03
import Collatz.FourRise.Size532.Fall23Part04
import Collatz.FourRise.Size532.Fall23Part05
import Collatz.FourRise.Size532.Fall23Part06
import Collatz.FourRise.Size532.Fall23Part07
import Collatz.FourRise.Size532.Fall23Part08
import Collatz.FourRise.Size532.Fall23Part09
import Collatz.FourRise.Size532.Fall23Part10
import Collatz.FourRise.Size532.Fall23Part11
import Collatz.FourRise.Size532.Fall23Part12

namespace Collatz.FourRise.Dyadic.Run532.Fall23

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 1200
set_option Elab.async false

theorem coverage :
    Slice.Done (Windows.grid table 532 554 1088 556 23 53 15 9 518) 0 (Windows.volume 532 15 53) := by
  have h := part1
  have h := h.append part2
  have h := h.append part3
  have h := h.append part4
  have h := h.append part5
  have h := h.append part6
  have h := h.append part7
  have h := h.append part8
  have h := h.append part9
  have h := h.append part10
  have h := h.append part11
  have h := h.append part12
  exact h

theorem limits : Windows.Limits 532 556 23 15 9 :=
  ⟨by decide, by decide, by decide +kernel, by decide⟩

theorem checked : Windows.Band 532 554 1088 556 23 53 15 9 (top.get 1088) :=
  Windows.finish (t := table) (r := 518) (by decide) (by decide) (by decide) directory coverage

end Collatz.FourRise.Dyadic.Run532.Fall23
