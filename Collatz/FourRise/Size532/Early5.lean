import Collatz.FourRise.Size532.Boundary

namespace Collatz.FourRise.Dyadic.Run532

set_option exponentiation.threshold 1100
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (315+j)) count 217 batchSize 1 as row5

theorem early5 : Slice.Done (early top) 315 532 := shifted row5

end Collatz.FourRise.Dyadic.Run532
