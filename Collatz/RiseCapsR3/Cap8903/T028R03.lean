import Collatz.RiseCapsR3.Cap8903.T028Tab
import Collatz.RiseCapsR3.Cap8903.T028R02

namespace Collatz.RiseCapsR3.Cap8903.T028
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 211 to 219 step 3 as rPart3_s1

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 219 to 227 step 3 as rPart3_s2

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 227 to 235 step 3 as rPart3_s3

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 235 to 243 step 3 as rPart3_s4

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 243 to 246 step 3 as rPart3_s5

theorem rPart3 : CertSideR3 pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 211 246 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) rPart3_s5)

end Collatz.RiseCapsR3.Cap8903.T028
