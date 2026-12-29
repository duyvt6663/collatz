import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early12

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (348 + j)) count 38 batchSize 1 as row14

theorem early14 : Slice.Done (early top) 348 386 := shifted row14

end Collatz.FourRise.Dyadic.Run852
