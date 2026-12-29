import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early17

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (583 + j)) count 79 batchSize 1 as row19

theorem early19 : Slice.Done (early top) 583 662 := shifted row19

end Collatz.FourRise.Dyadic.Run852
