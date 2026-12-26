import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early2

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (67 + j)) count 23 batchSize 1 as row4

theorem early4 : Slice.Done (early top) 67 90 := shifted row4

end Collatz.FourRise.Dyadic.Run852
