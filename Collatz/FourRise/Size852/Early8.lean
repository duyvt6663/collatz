import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early6

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (165 + j)) count 27 batchSize 1 as row8

theorem early8 : Slice.Done (early top) 165 192 := shifted row8

end Collatz.FourRise.Dyadic.Run852
