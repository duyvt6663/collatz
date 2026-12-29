import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early15

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (471 + j)) count 51 batchSize 1 as row17

theorem early17 : Slice.Done (early top) 471 522 := shifted row17

end Collatz.FourRise.Dyadic.Run852
