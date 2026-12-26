import Collatz.RiseCapsR3.Cap1371.T005Tab
import Collatz.RiseCapsR3.Cap1371.Cutoffs01

namespace Collatz.RiseCapsR3.Cap1371.T005
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 1024 to 1113 step 38 as rPart3_s1

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 1113 to 1283 step 53 as rPart3_s2

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 1283 to 1372 step 128 as rPart3_s3

theorem rPart3 : CertSideR3 pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 1024 1372 :=
  (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) rPart3_s3)

end Collatz.RiseCapsR3.Cap1371.T005
