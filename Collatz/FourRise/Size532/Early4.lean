import Collatz.FourRise.Size532.Boundary

namespace Collatz.FourRise.Dyadic.Run532

set_option exponentiation.threshold 1100
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (215+j)) count 100 batchSize 1 as row4

theorem early4 : Slice.Done (early top) 215 315 := shifted row4

end Collatz.FourRise.Dyadic.Run532
