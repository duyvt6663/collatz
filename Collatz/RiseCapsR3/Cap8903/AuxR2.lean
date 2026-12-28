import Collatz.RiseCapsStaticR3Builder

namespace Collatz.RiseCapsR3.Cap8903
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r2AuxPart 8891 8909 from 0 to 8891 step 4096 as auxR2_8891_8909

r2AuxPart 8906 8923 from 0 to 8906 step 4096 as auxR2_8906_8923

end Collatz.RiseCapsR3.Cap8903
