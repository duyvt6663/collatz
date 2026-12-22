import Collatz.FourRise.Size333.Scale8Keys
import Collatz.FourRise.Size333.Scale8Part01
import Collatz.FourRise.Size333.Scale8Part02
import Collatz.FourRise.Size333.Scale8Part03
import Collatz.FourRise.Size333.Scale8Part04
import Collatz.FourRise.Size333.Scale8Part05

namespace Collatz.FourRise.Dyadic.Run333.Scale8

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

theorem coverage :
    Slice.Done (Pieces.atCell table 333 354 689 356 328 8) 0 (Pieces.volume 333 8) := by
  have h := part1
  have h := h.append part2
  have h := h.append part3
  have h := h.append part4
  have h := h.append part5
  exact h

theorem checked : Band 333 354 689 356 (top.get 689) 8 :=
  Pieces.finish (t := table) (r := 328) (by decide) (by decide) (by decide) (by decide)
    directory coverage

end Collatz.FourRise.Dyadic.Run333.Scale8
