import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap5582.AuxR2

namespace Collatz.RiseCapsR3.Cap5582
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3CutoffsPart 5582 5604 from 4188 to 5582 step 256 as cutPart4

end Collatz.RiseCapsR3.Cap5582
