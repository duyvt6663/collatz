import Collatz.FourRise.Size333.Scale4Keys
import Collatz.FourRise.Size333.Scale4Part01
import Collatz.FourRise.Size333.Scale4Part02
import Collatz.FourRise.Size333.Scale4Part03
import Collatz.FourRise.Size333.Scale4Part04

namespace Collatz.FourRise.Dyadic.Run333.Scale4

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

theorem coverage :
    Slice.Done (Pieces.atCell table 333 354 689 356 332 4) 0 (Pieces.volume 333 4) := by
  have h := part1
  have h := h.append part2
  have h := h.append part3
  have h := h.append part4
  exact h

theorem checked : Band 333 354 689 356 (top.get 689) 4 :=
  Pieces.finish (t := table) (r := 332) (by decide) (by decide) (by decide) (by decide)
    directory coverage

end Collatz.FourRise.Dyadic.Run333.Scale4
