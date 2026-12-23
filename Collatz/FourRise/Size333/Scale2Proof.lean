import Collatz.FourRise.Size333.Scale2Keys
import Collatz.FourRise.Size333.Scale2Part01
import Collatz.FourRise.Size333.Scale2Part02
import Collatz.FourRise.Size333.Scale2Part03

namespace Collatz.FourRise.Dyadic.Run333.Scale2

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

theorem coverage :
    Slice.Done (Pieces.atCell table 333 354 689 356 334 2) 0 (Pieces.volume 333 2) := by
  have h := part1
  have h := h.append part2
  have h := h.append part3
  exact h

theorem checked : Band 333 354 689 356 (top.get 689) 2 :=
  Pieces.finish (t := table) (r := 334) (by decide) (by decide) (by decide) (by decide)
    directory coverage

end Collatz.FourRise.Dyadic.Run333.Scale2
