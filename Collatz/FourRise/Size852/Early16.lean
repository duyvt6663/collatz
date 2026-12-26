import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early14

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (426 + j)) count 45 batchSize 1 as row16

theorem early16 : Slice.Done (early top) 426 471 := shifted row16

end Collatz.FourRise.Dyadic.Run852
