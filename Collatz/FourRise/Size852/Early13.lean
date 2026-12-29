import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early11

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (313 + j)) count 35 batchSize 1 as row13

theorem early13 : Slice.Done (early top) 313 348 := shifted row13

end Collatz.FourRise.Dyadic.Run852
