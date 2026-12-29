import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early13

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (386 + j)) count 40 batchSize 1 as row15

theorem early15 : Slice.Done (early top) 386 426 := shifted row15

end Collatz.FourRise.Dyadic.Run852
