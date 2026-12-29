import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early9

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (250 + j)) count 31 batchSize 1 as row11

theorem early11 : Slice.Done (early top) 250 281 := shifted row11

end Collatz.FourRise.Dyadic.Run852
