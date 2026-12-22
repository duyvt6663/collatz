import Collatz.FourRise.Size532.Fall107Keys
import Collatz.FourRise.Size532.Fall107Part01
import Collatz.FourRise.Size532.Fall107Part02
import Collatz.FourRise.Size532.Fall107Part03
import Collatz.FourRise.Size532.Fall107Part04
import Collatz.FourRise.Size532.Fall107Part05
import Collatz.FourRise.Size532.Fall107Part06
import Collatz.FourRise.Size532.Fall107Part07
import Collatz.FourRise.Size532.Fall107Part08
import Collatz.FourRise.Size532.Fall107Part09
import Collatz.FourRise.Size532.Fall107Part10
import Collatz.FourRise.Size532.Fall107Part11
import Collatz.FourRise.Size532.Fall107Part12
import Collatz.FourRise.Size532.Fall107Part13
import Collatz.FourRise.Size532.Fall107Part14
import Collatz.FourRise.Size532.Fall107Part15
import Collatz.FourRise.Size532.Fall107Part16
import Collatz.FourRise.Size532.Fall107Part17
import Collatz.FourRise.Size532.Fall107Part18
import Collatz.FourRise.Size532.Fall107Part19

namespace Collatz.FourRise.Dyadic.Run532.Fall107

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 1200
set_option Elab.async false

theorem coverage :
    Slice.Done (Windows.grid table 532 554 1088 556 107 188 68 40 465) 0 (Windows.volume 532 68 188) := by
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
  have h := h.append part18
  have h := h.append part19
  exact h

theorem limits : Windows.Limits 532 556 107 68 40 :=
  ⟨by decide, by decide, by decide +kernel, by decide⟩

theorem checked : Windows.Band 532 554 1088 556 107 188 68 40 (top.get 1088) :=
  Windows.finish (t := table) (r := 465) (by decide) (by decide) (by decide) directory coverage

end Collatz.FourRise.Dyadic.Run532.Fall107
