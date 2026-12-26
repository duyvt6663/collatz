import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early16

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (522 + j)) count 61 batchSize 1 as row18

theorem early18 : Slice.Done (early top) 522 583 := shifted row18

end Collatz.FourRise.Dyadic.Run852
