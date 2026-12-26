import Collatz.RiseCapsStaticR3Builder

namespace Collatz.RiseCapsR3.Cap5582
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r2AuxPart 5568 5587 from 0 to 5568 step 4096 as auxR2_5568_5587

r2AuxPart 5584 5600 from 0 to 5584 step 4096 as auxR2_5584_5600

end Collatz.RiseCapsR3.Cap5582
