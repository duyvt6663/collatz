import Collatz.FourRise.Size852.PureInv852
import Collatz.FourRise.Size852.Fall2Part003
import Collatz.FourRise.Size852.Fall2Part004

namespace Collatz.FourRise.Dyadic.Run852.Fall9
open Collatz.FourRise.Dyadic.Run852 Collatz.FourRise.PureKernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2000
set_option Elab.async false

noncomputable def pt : PureTable := pureTable3% invs852 861 870 22 1 3

end Collatz.FourRise.Dyadic.Run852.Fall9
