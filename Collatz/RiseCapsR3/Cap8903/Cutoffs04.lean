import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap8903.AuxR2

namespace Collatz.RiseCapsR3.Cap8903
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3CutoffsPart 8903 8929 from 6678 to 8903 step 256 as cutPart4

end Collatz.RiseCapsR3.Cap8903
