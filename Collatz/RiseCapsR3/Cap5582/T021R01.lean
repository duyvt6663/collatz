import Collatz.RiseCapsR3.Cap5582.T021Tab
import Collatz.RiseCapsR3.Cap5582.T019R01

namespace Collatz.RiseCapsR3.Cap5582.T021
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 0 to 79 step 19 as rPart1_s1

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 79 to 112 step 13 as rPart1_s2

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 112 to 137 step 11 as rPart1_s3

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 137 to 158 step 9 as rPart1_s4

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 158 to 177 step 8 as rPart1_s5

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 177 to 194 step 7 as rPart1_s6

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 194 to 210 step 7 as rPart1_s7

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 210 to 224 step 6 as rPart1_s8

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 224 to 238 step 6 as rPart1_s9

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 238 to 251 step 6 as rPart1_s10

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 251 to 263 step 5 as rPart1_s11

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 263 to 275 step 5 as rPart1_s12

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 275 to 286 step 5 as rPart1_s13

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 286 to 297 step 5 as rPart1_s14

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 297 to 308 step 4 as rPart1_s15

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 308 to 314 step 4 as rPart1_s16

theorem rPart1 : CertSideR3 pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 0 314 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16))))

end Collatz.RiseCapsR3.Cap5582.T021
