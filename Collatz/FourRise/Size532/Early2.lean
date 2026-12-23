import Collatz.FourRise.Size532.Boundary

namespace Collatz.FourRise.Dyadic.Run532

set_option exponentiation.threshold 1100
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (60+j)) count 70 batchSize 1 as row2

theorem early2 : Slice.Done (early top) 60 130 := shifted row2

end Collatz.FourRise.Dyadic.Run532
