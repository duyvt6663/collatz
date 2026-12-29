import Collatz.FourRise.Size852.Boundary

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (22 + j)) count 22 batchSize 1 as row2

theorem early2 : Slice.Done (early top) 22 44 := shifted row2

end Collatz.FourRise.Dyadic.Run852
