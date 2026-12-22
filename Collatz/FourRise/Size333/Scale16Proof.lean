import Collatz.FourRise.Size333.Scale16Keys
import Collatz.FourRise.Size333.Scale16Part01
import Collatz.FourRise.Size333.Scale16Part02
import Collatz.FourRise.Size333.Scale16Part03
import Collatz.FourRise.Size333.Scale16Part04
import Collatz.FourRise.Size333.Scale16Part05
import Collatz.FourRise.Size333.Scale16Part06
import Collatz.FourRise.Size333.Scale16Part07
import Collatz.FourRise.Size333.Scale16Part08

namespace Collatz.FourRise.Dyadic.Run333.Scale16

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

theorem coverage :
    Slice.Done (Pieces.atCell table 333 354 689 356 320 16) 0 (Pieces.volume 333 16) := by
  have h := part1
  have h := h.append part2
  have h := h.append part3
  have h := h.append part4
  have h := h.append part5
  have h := h.append part6
  have h := h.append part7
  have h := h.append part8
  exact h

theorem checked : Band 333 354 689 356 (top.get 689) 16 :=
  Pieces.finish (t := table) (r := 320) (by decide) (by decide) (by decide) (by decide)
    directory coverage

end Collatz.FourRise.Dyadic.Run333.Scale16
