import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early4

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (115 + j)) count 25 batchSize 1 as row6

theorem early6 : Slice.Done (early top) 115 140 := shifted row6

end Collatz.FourRise.Dyadic.Run852
