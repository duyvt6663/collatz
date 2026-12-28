import Collatz.RiseCapsR3.Cap5582.T021Tab
import Collatz.RiseCapsR3.Cap5582.Batch007

namespace Collatz.RiseCapsR3.Cap5582.T021
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 450 to 459 step 4 as rPart3_s1

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 459 to 468 step 4 as rPart3_s2

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 468 to 478 step 4 as rPart3_s3

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 478 to 488 step 4 as rPart3_s4

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 488 to 498 step 4 as rPart3_s5

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 498 to 508 step 4 as rPart3_s6

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 508 to 518 step 4 as rPart3_s7

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 518 to 528 step 4 as rPart3_s8

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 528 to 539 step 5 as rPart3_s9

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 539 to 550 step 5 as rPart3_s10

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 550 to 561 step 5 as rPart3_s11

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 561 to 572 step 5 as rPart3_s12

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 572 to 584 step 5 as rPart3_s13

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 584 to 596 step 5 as rPart3_s14

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 596 to 608 step 5 as rPart3_s15

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 608 to 614 step 6 as rPart3_s16

theorem rPart3 : CertSideR3 pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 450 614 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16))))

end Collatz.RiseCapsR3.Cap5582.T021
