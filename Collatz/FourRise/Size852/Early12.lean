import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early10

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (281 + j)) count 32 batchSize 1 as row12

theorem early12 : Slice.Done (early top) 281 313 := shifted row12

end Collatz.FourRise.Dyadic.Run852
