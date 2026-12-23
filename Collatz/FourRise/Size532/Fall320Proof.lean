import Collatz.FourRise.Size532.Fall320Keys
import Collatz.FourRise.Size532.Fall320Part01
import Collatz.FourRise.Size532.Fall320Part02
import Collatz.FourRise.Size532.Fall320Part03
import Collatz.FourRise.Size532.Fall320Part04
import Collatz.FourRise.Size532.Fall320Part05
import Collatz.FourRise.Size532.Fall320Part06
import Collatz.FourRise.Size532.Fall320Part07
import Collatz.FourRise.Size532.Fall320Part08
import Collatz.FourRise.Size532.Fall320Part09
import Collatz.FourRise.Size532.Fall320Part10
import Collatz.FourRise.Size532.Fall320Part11
import Collatz.FourRise.Size532.Fall320Part12
import Collatz.FourRise.Size532.Fall320Part13
import Collatz.FourRise.Size532.Fall320Part14
import Collatz.FourRise.Size532.Fall320Part15
import Collatz.FourRise.Size532.Fall320Part16
import Collatz.FourRise.Size532.Fall320Part17
import Collatz.FourRise.Size532.Fall320Part18
import Collatz.FourRise.Size532.Fall320Part19
import Collatz.FourRise.Size532.Fall320Part20
import Collatz.FourRise.Size532.Fall320Part21
import Collatz.FourRise.Size532.Fall320Part22

namespace Collatz.FourRise.Dyadic.Run532.Fall320

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 1200
set_option Elab.async false

theorem coverage :
    Slice.Done (Windows.grid table 532 554 1088 556 320 999 202 119 331) 0 (Windows.volume 532 202 999) := by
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

theorem limits : Windows.Limits 532 556 320 202 119 :=
  ⟨by decide, by decide, by decide +kernel, by decide⟩

theorem checked : Windows.Band 532 554 1088 556 320 999 202 119 (top.get 1088) :=
  Windows.finish (t := table) (r := 331) (by decide) (by decide) (by decide) directory coverage

end Collatz.FourRise.Dyadic.Run532.Fall320
