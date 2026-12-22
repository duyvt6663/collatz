import Collatz.FourRise.Size333.Scale32Keys
import Collatz.FourRise.Size333.Scale32Part01
import Collatz.FourRise.Size333.Scale32Part02
import Collatz.FourRise.Size333.Scale32Part03
import Collatz.FourRise.Size333.Scale32Part04
import Collatz.FourRise.Size333.Scale32Part05
import Collatz.FourRise.Size333.Scale32Part06
import Collatz.FourRise.Size333.Scale32Part07
import Collatz.FourRise.Size333.Scale32Part08
import Collatz.FourRise.Size333.Scale32Part09
import Collatz.FourRise.Size333.Scale32Part10
import Collatz.FourRise.Size333.Scale32Part11

namespace Collatz.FourRise.Dyadic.Run333.Scale32

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

theorem coverage :
    Slice.Done (Pieces.atCell table 333 354 689 356 304 32) 0 (Pieces.volume 333 32) := by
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
  exact h

theorem checked : Band 333 354 689 356 (top.get 689) 32 :=
  Pieces.finish (t := table) (r := 304) (by decide) (by decide) (by decide) (by decide)
    directory coverage

end Collatz.FourRise.Dyadic.Run333.Scale32
