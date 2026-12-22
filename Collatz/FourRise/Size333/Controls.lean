import Collatz.FourRise.Size333.Boundary

/-! Two failure tests for the 333-bit certificate. -/
namespace Collatz.FourRise.Dyadic.Run333.Controls

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

-- The original unaligned table loses required entries already at b = 3.
private noncomputable def raw := fourData% 333 354 21 4
example : Pieces.keys raw 689 356 335 1 = false := by decide +kernel
example : Pieces.keys top 689 356 335 1 = true := by decide +kernel

private noncomputable def tests := Pieces.atCell top 333 354 689 356 335 1

-- Index 12 has (a,s,l) = (1,4,1). A missing position must break the join.
example : Slice.Done tests 0 18 := by
  have left : Slice.Done tests 0 12 := Slice.of_interval (by decide +kernel)
  have right : Slice.Done tests 13 18 := Slice.of_interval (by decide +kernel)
  fail_if_success exact left.append right
  have middle : Slice.Done tests 12 13 := Slice.of_interval (by decide +kernel)
  exact (left.append middle).append right

end Collatz.FourRise.Dyadic.Run333.Controls
