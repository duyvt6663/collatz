import Collatz.FourRise.Size333.Scale64Keys
import Collatz.FourRise.Size333.Scale64Part01
import Collatz.FourRise.Size333.Scale64Part02
import Collatz.FourRise.Size333.Scale64Part03
import Collatz.FourRise.Size333.Scale64Part04
import Collatz.FourRise.Size333.Scale64Part05
import Collatz.FourRise.Size333.Scale64Part06
import Collatz.FourRise.Size333.Scale64Part07
import Collatz.FourRise.Size333.Scale64Part08
import Collatz.FourRise.Size333.Scale64Part09
import Collatz.FourRise.Size333.Scale64Part10
import Collatz.FourRise.Size333.Scale64Part11
import Collatz.FourRise.Size333.Scale64Part12
import Collatz.FourRise.Size333.Scale64Part13

namespace Collatz.FourRise.Dyadic.Run333.Scale64

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

theorem coverage :
    Slice.Done (Pieces.atCell table 333 354 689 356 272 64) 0 (Pieces.volume 333 64) := by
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
  exact h

theorem checked : Band 333 354 689 356 (top.get 689) 64 :=
  Pieces.finish (t := table) (r := 272) (by decide) (by decide) (by decide) (by decide)
    directory coverage

end Collatz.FourRise.Dyadic.Run333.Scale64
