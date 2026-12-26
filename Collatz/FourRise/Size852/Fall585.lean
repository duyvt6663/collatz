import Collatz.FourRise.Size852.PureInv852

namespace Collatz.FourRise.Dyadic.Run852.Fall585
open Collatz.FourRise.Dyadic.Run852 Collatz.FourRise.PureKernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2000
set_option Elab.async false

noncomputable def pt : PureTable := pureTable3% invs852 1220 511 22 8 3

end Collatz.FourRise.Dyadic.Run852.Fall585
