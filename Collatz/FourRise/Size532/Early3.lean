import Collatz.FourRise.Size532.Boundary

namespace Collatz.FourRise.Dyadic.Run532

set_option exponentiation.threshold 1100
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (130+j)) count 85 batchSize 1 as row3

theorem early3 : Slice.Done (early top) 130 215 := shifted row3

end Collatz.FourRise.Dyadic.Run532
