import Collatz.RiseCapsR3.Cap5582.T019Tab
import Collatz.RiseCapsR3.Cap5582.T018R01

namespace Collatz.RiseCapsR3.Cap5582.T019
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 0 to 67 step 16 as rPart1_s1

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 67 to 100 step 16 as rPart1_s2

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 100 to 133 step 16 as rPart1_s3

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 133 to 166 step 16 as rPart1_s4

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 166 to 199 step 16 as rPart1_s5

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 199 to 232 step 16 as rPart1_s6

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 232 to 265 step 16 as rPart1_s7

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 265 to 298 step 16 as rPart1_s8

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 298 to 331 step 16 as rPart1_s9

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 331 to 364 step 16 as rPart1_s10

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 364 to 374 step 16 as rPart1_s11

theorem rPart1 : CertSideR3 pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 0 374 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap5582.T019
