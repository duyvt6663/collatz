import Collatz.RiseCapsR3.Cap8903.T025Tab
import Collatz.RiseCapsR3.Cap8903.T023R02

namespace Collatz.RiseCapsR3.Cap8903.T025
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 268 to 276 step 3 as rPart2_s1

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 276 to 284 step 3 as rPart2_s2

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 284 to 292 step 3 as rPart2_s3

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 292 to 300 step 3 as rPart2_s4

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 300 to 308 step 3 as rPart2_s5

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 308 to 315 step 3 as rPart2_s6

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 315 to 322 step 3 as rPart2_s7

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 322 to 329 step 3 as rPart2_s8

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 329 to 336 step 3 as rPart2_s9

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 336 to 343 step 3 as rPart2_s10

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 343 to 350 step 3 as rPart2_s11

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 350 to 357 step 3 as rPart2_s12

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 357 to 364 step 2 as rPart2_s13

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 364 to 370 step 2 as rPart2_s14

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 370 to 376 step 2 as rPart2_s15

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 376 to 379 step 2 as rPart2_s16

theorem rPart2 : CertSideR3 pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 268 379 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16))))

end Collatz.RiseCapsR3.Cap8903.T025
