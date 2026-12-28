import Collatz.RiseCapsR3.Cap8903.T017Tab
import Collatz.RiseCapsR3.Cap8903.Batch008

namespace Collatz.RiseCapsR3.Cap8903.T017
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 3699 to 3876 step 88 as rPart3_s1

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 3876 to 4003 step 88 as rPart3_s2

theorem rPart3 : CertSideR3 pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 3699 4003 :=
  (CertSideR3.join rPart3_s1 rPart3_s2)

end Collatz.RiseCapsR3.Cap8903.T017
