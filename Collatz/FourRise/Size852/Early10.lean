import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early8

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (221 + j)) count 29 batchSize 1 as row10

theorem early10 : Slice.Done (early top) 221 250 := shifted row10

end Collatz.FourRise.Dyadic.Run852
