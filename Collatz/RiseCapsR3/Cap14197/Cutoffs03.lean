import Collatz.RiseCapsStaticR3Builder
-- Order of compilation only: this bound is compiled after the one before it.
import Collatz.RiseCapsR3.Cap8903.Complete

namespace Collatz.RiseCapsR3.Cap14197
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3CutoffsPart 14197 14227 from 7100 to 10650 step 256 as cutPart3

end Collatz.RiseCapsR3.Cap14197
