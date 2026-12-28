import Collatz.RiseCapsR3.Cap5582.T021Tab
import Collatz.RiseCapsR3.Cap5582.T019R02

namespace Collatz.RiseCapsR3.Cap5582.T021
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 314 to 324 step 4 as rPart2_s1

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 324 to 334 step 4 as rPart2_s2

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 334 to 343 step 4 as rPart2_s3

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 343 to 352 step 4 as rPart2_s4

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 352 to 361 step 4 as rPart2_s5

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 361 to 370 step 4 as rPart2_s6

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 370 to 379 step 4 as rPart2_s7

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 379 to 387 step 3 as rPart2_s8

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 387 to 395 step 3 as rPart2_s9

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 395 to 403 step 3 as rPart2_s10

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 403 to 412 step 3 as rPart2_s11

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 412 to 421 step 4 as rPart2_s12

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 421 to 430 step 4 as rPart2_s13

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 430 to 439 step 4 as rPart2_s14

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 439 to 448 step 4 as rPart2_s15

r3SideRPart pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 from 448 to 450 step 4 as rPart2_s16

theorem rPart2 : CertSideR3 pt 5582 5604 1 896 896 true 558 327 34 21 5600 5 314 450 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16))))

end Collatz.RiseCapsR3.Cap5582.T021
