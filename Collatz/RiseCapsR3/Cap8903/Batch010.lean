import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap8903.T028R01

open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

namespace Collatz.RiseCapsR3.Cap8903.T024
noncomputable def pt : R3Table :=
  r3Table% 8903 8929 5248 5621 0 160 128 75 34 1 3674 129 1 19 17 "1cda4a18a0d1e00c2;34866f0500d2b00c2;f40700e80daa00d5"
r3SideRPart pt 8903 8929 5248 160 895 false 128 75 34 3301 3674 1 from 0 to 174 step 43 as rSeg1_s1
r3SideRPart pt 8903 8929 5248 160 895 false 128 75 34 3301 3674 1 from 174 to 246 step 30 as rSeg1_s2
r3SideRPart pt 8903 8929 5248 160 895 false 128 75 34 3301 3674 1 from 246 to 308 step 30 as rSeg1_s3
r3SideRPart pt 8903 8929 5248 160 895 false 128 75 34 3301 3674 1 from 308 to 370 step 30 as rSeg1_s4
r3SideRPart pt 8903 8929 5248 160 895 false 128 75 34 3301 3674 1 from 370 to 374 step 30 as rSeg1_s5
theorem rSeg1 : CertSideR3 pt 8903 8929 5248 160 895 false 128 75 34 3301 3674 1 0 374 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) (CertSideR3.join rSeg1_s3 rSeg1_s4)) rSeg1_s5)
r3SideLPart pt 8903 8929 5248 5621 false 160 128 75 34 1 3674 129 1 3674 from 0 to 29 step 25 as lPart1
end Collatz.RiseCapsR3.Cap8903.T024
