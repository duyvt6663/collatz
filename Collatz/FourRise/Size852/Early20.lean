import Collatz.FourRise.Size852.Boundary
import Collatz.FourRise.Size852.Early18

namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (fun j => early top (662 + j)) count 190 batchSize 1 as row20

theorem early20 : Slice.Done (early top) 662 852 := shifted row20

end Collatz.FourRise.Dyadic.Run852
