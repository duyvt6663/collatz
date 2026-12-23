import Collatz.FourRise.Size532.Boundary

namespace Collatz.FourRise.Dyadic.Run532

set_option exponentiation.threshold 1100
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (0+j)) count 60 batchSize 1 as row1

theorem early1 : Slice.Done (early top) 0 60 := shifted row1

end Collatz.FourRise.Dyadic.Run532
