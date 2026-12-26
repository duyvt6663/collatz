import Collatz.FourRise.PureBuilder
import Collatz.FourRise.Size852.Pair858Cert

namespace Collatz.FourRise.Dyadic.Run852
open Collatz.FourRise.PureKernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2000
set_option Elab.async false

noncomputable def invs852 : Nat := purePowers% 1733 881

end Collatz.FourRise.Dyadic.Run852
