import Collatz.FourRise.Size333.Scale128Keys
import Collatz.FourRise.Size333.Scale128Part01
import Collatz.FourRise.Size333.Scale128Part02
import Collatz.FourRise.Size333.Scale128Part03
import Collatz.FourRise.Size333.Scale128Part04
import Collatz.FourRise.Size333.Scale128Part05

namespace Collatz.FourRise.Dyadic.Run333.Scale128

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

theorem coverage :
    Slice.Done (Pieces.atCell table 333 354 689 356 208 128) 0 (Pieces.volume 333 128) := by
  have h := part1
  have h := h.append part2
  have h := h.append part3
  have h := h.append part4
  have h := h.append part5
  exact h

theorem checked : Band 333 354 689 356 (top.get 689) 128 :=
  Pieces.finish (t := table) (r := 208) (by decide) (by decide) (by decide) (by decide)
    directory coverage

end Collatz.FourRise.Dyadic.Run333.Scale128
