import Collatz.RiseCapsR3.Cap5582.T019Tab
import Collatz.RiseCapsR3.Cap5582.T018R02

namespace Collatz.RiseCapsR3.Cap5582.T019
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 374 to 407 step 16 as rPart2_s1

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 407 to 440 step 16 as rPart2_s2

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 440 to 473 step 16 as rPart2_s3

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 473 to 506 step 16 as rPart2_s4

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 506 to 539 step 16 as rPart2_s5

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 539 to 572 step 16 as rPart2_s6

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 572 to 605 step 16 as rPart2_s7

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 605 to 638 step 16 as rPart2_s8

r3SideRPart pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 from 638 to 669 step 16 as rPart2_s9

theorem rPart2 : CertSideR3 pt 5582 5604 896 160 895 false 656 384 34 23 4705 7 374 669 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) rPart2_s9)

end Collatz.RiseCapsR3.Cap5582.T019
