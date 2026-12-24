import Collatz.FourRise.Size532.Fall188Keys
import Collatz.FourRise.Size532.Fall188Part01
import Collatz.FourRise.Size532.Fall188Part02
import Collatz.FourRise.Size532.Fall188Part03
import Collatz.FourRise.Size532.Fall188Part04
import Collatz.FourRise.Size532.Fall188Part05
import Collatz.FourRise.Size532.Fall188Part06
import Collatz.FourRise.Size532.Fall188Part07
import Collatz.FourRise.Size532.Fall188Part08
import Collatz.FourRise.Size532.Fall188Part09
import Collatz.FourRise.Size532.Fall188Part10
import Collatz.FourRise.Size532.Fall188Part11
import Collatz.FourRise.Size532.Fall188Part12
import Collatz.FourRise.Size532.Fall188Part13
import Collatz.FourRise.Size532.Fall188Part14
import Collatz.FourRise.Size532.Fall188Part15
import Collatz.FourRise.Size532.Fall188Part16
import Collatz.FourRise.Size532.Fall188Part17
import Collatz.FourRise.Size532.Fall188Part18
import Collatz.FourRise.Size532.Fall188Part19
import Collatz.FourRise.Size532.Fall188Part20
import Collatz.FourRise.Size532.Fall188Part21
import Collatz.FourRise.Size532.Fall188Part22

namespace Collatz.FourRise.Dyadic.Run532.Fall188

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 1200
set_option Elab.async false

theorem coverage :
    Slice.Done (Windows.grid table 532 554 1088 556 188 320 119 70 414) 0 (Windows.volume 532 119 320) := by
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
  have h := h.append part20
  have h := h.append part21
  have h := h.append part22
  exact h

theorem limits : Windows.Limits 532 556 188 119 70 :=
  ⟨by decide, by decide, by decide +kernel, by decide⟩

theorem checked : Windows.Band 532 554 1088 556 188 320 119 70 (top.get 1088) :=
  Windows.finish (t := table) (r := 414) (by decide) (by decide) (by decide) directory coverage

end Collatz.FourRise.Dyadic.Run532.Fall188
