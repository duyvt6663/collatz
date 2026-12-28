import Collatz.RiseCapsStaticR3Builder
-- Order of compilation only: this bound is compiled after the one before it.
import Collatz.RiseCapsR3.Cap14197.Complete

namespace Collatz.RiseCapsR3.Cap22633
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r2AuxPart 22596 22615 from 0 to 22596 step 4096 as auxR2_22596_22615

r2AuxPart 22621 22640 from 0 to 22621 step 4096 as auxR2_22621_22640

r2AuxPart 22632 22649 from 0 to 22632 step 4096 as auxR2_22632_22649

r2AuxPart 22636 22654 from 0 to 22636 step 4096 as auxR2_22636_22654

end Collatz.RiseCapsR3.Cap22633
