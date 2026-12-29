import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early1

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (44 + j)) count 23 batchSize 1 as row3

theorem early3 : Slice.Done (early top) 44 67 := shifted row3

end Collatz.FourRise.Dyadic.Run852
