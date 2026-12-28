import Collatz.RiseCapsR3.Cap5582.T016Tab

namespace Collatz.RiseCapsR3.Cap5582.T016
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 0 to 79 step 19 as rPart1_s1

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 79 to 113 step 16 as rPart1_s2

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 113 to 146 step 16 as rPart1_s3

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 146 to 179 step 16 as rPart1_s4

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 179 to 212 step 16 as rPart1_s5

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 212 to 245 step 16 as rPart1_s6

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 245 to 278 step 16 as rPart1_s7

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 278 to 311 step 16 as rPart1_s8

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 311 to 344 step 16 as rPart1_s9

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 344 to 377 step 16 as rPart1_s10

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 377 to 387 step 16 as rPart1_s11

theorem rPart1 : CertSideR3 pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 0 387 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap5582.T016
