import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early3

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (90 + j)) count 25 batchSize 1 as row5

theorem early5 : Slice.Done (early top) 90 115 := shifted row5

end Collatz.FourRise.Dyadic.Run852
