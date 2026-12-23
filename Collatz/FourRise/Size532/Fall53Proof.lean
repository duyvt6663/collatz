import Collatz.FourRise.Size532.Fall53Keys
import Collatz.FourRise.Size532.Fall53Part01
import Collatz.FourRise.Size532.Fall53Part02
import Collatz.FourRise.Size532.Fall53Part03
import Collatz.FourRise.Size532.Fall53Part04
import Collatz.FourRise.Size532.Fall53Part05
import Collatz.FourRise.Size532.Fall53Part06
import Collatz.FourRise.Size532.Fall53Part07
import Collatz.FourRise.Size532.Fall53Part08
import Collatz.FourRise.Size532.Fall53Part09
import Collatz.FourRise.Size532.Fall53Part10
import Collatz.FourRise.Size532.Fall53Part11
import Collatz.FourRise.Size532.Fall53Part12
import Collatz.FourRise.Size532.Fall53Part13
import Collatz.FourRise.Size532.Fall53Part14
import Collatz.FourRise.Size532.Fall53Part15
import Collatz.FourRise.Size532.Fall53Part16
import Collatz.FourRise.Size532.Fall53Part17

namespace Collatz.FourRise.Dyadic.Run532.Fall53

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 1200
set_option Elab.async false

theorem coverage :
    Slice.Done (Windows.grid table 532 554 1088 556 53 107 34 20 499) 0 (Windows.volume 532 34 107) := by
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
  have h := h.append part13
  have h := h.append part14
  have h := h.append part15
  have h := h.append part16
  have h := h.append part17
  exact h

theorem limits : Windows.Limits 532 556 53 34 20 :=
  ⟨by decide, by decide, by decide +kernel, by decide⟩

theorem checked : Windows.Band 532 554 1088 556 53 107 34 20 (top.get 1088) :=
  Windows.finish (t := table) (r := 499) (by decide) (by decide) (by decide) directory coverage

end Collatz.FourRise.Dyadic.Run532.Fall53
