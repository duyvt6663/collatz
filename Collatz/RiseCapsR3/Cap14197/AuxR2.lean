import Collatz.RiseCapsStaticR3Builder
-- Order of compilation only: this bound is compiled after the one before it.
import Collatz.RiseCapsR3.Cap8903.Complete

namespace Collatz.RiseCapsR3.Cap14197
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r2AuxPart 14160 14182 from 0 to 14160 step 4096 as auxR2_14160_14182

r2AuxPart 14186 14205 from 0 to 14186 step 4096 as auxR2_14186_14205

r2AuxPart 14202 14218 from 0 to 14202 step 4096 as auxR2_14202_14218

end Collatz.RiseCapsR3.Cap14197
