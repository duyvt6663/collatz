import Collatz.RiseCapsR3.Cap5582.T021Tab

namespace Collatz.RiseCapsR3.Cap5582.T021
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 614 to 627 step 6 as rPart4_s1

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 627 to 640 step 6 as rPart4_s2

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 640 to 654 step 6 as rPart4_s3

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 654 to 668 step 6 as rPart4_s4

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 668 to 683 step 7 as rPart4_s5

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 683 to 699 step 7 as rPart4_s6

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 699 to 716 step 7 as rPart4_s7

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 716 to 734 step 8 as rPart4_s8

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 734 to 753 step 8 as rPart4_s9

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 753 to 773 step 9 as rPart4_s10

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 773 to 795 step 10 as rPart4_s11

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 795 to 820 step 11 as rPart4_s12

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 820 to 848 step 12 as rPart4_s13

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 848 to 883 step 15 as rPart4_s14

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 883 to 932 step 19 as rPart4_s15

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 932 to 1116 step 32 as rPart4_s16

theorem rPart4 : CertSideR3 pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 614 1116 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16))))

end Collatz.RiseCapsR3.Cap5582.T021
