import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap1371.T005R03

open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

namespace Collatz.RiseCapsR3.Cap1371.T004
noncomputable def pt : R3Table :=
  r3Table% 1371 1390 160 895 0 1 95 56 29 1 1230 96 1 19 17 "15752e0002fd0033;e2b636e034f0028;fd808780354003f;158b92e803900015"
r3SideRPart pt 1371 1390 160 1 63 false 95 56 29 19 1230 1 from 0 to 401 step 128 as rSeg1_s1
r3SideRPart pt 1371 1390 160 1 63 false 95 56 29 19 1230 1 from 401 to 782 step 128 as rSeg1_s2
r3SideRPart pt 1371 1390 160 1 63 false 95 56 29 19 1230 1 from 782 to 1163 step 128 as rSeg1_s3
r3SideRPart pt 1371 1390 160 1 63 false 95 56 29 19 1230 1 from 1163 to 1212 step 128 as rSeg1_s4
theorem rSeg1 : CertSideR3 pt 1371 1390 160 1 63 false 95 56 29 19 1230 1 0 1212 :=
  (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) (CertSideR3.join rSeg1_s3 rSeg1_s4))
r3SideLPart pt 1371 1390 160 895 false 1 95 56 29 1 1230 96 1 1230 from 0 to 13 step 17 as lPart1
end Collatz.RiseCapsR3.Cap1371.T004
