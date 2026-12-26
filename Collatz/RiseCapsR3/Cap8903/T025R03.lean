import Collatz.RiseCapsR3.Cap8903.T025Tab
import Collatz.RiseCapsR3.Cap8903.T023R03

namespace Collatz.RiseCapsR3.Cap8903.T025
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 379 to 385 step 2 as rPart3_s1

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 385 to 391 step 2 as rPart3_s2

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 391 to 397 step 2 as rPart3_s3

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 397 to 403 step 2 as rPart3_s4

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 403 to 409 step 2 as rPart3_s5

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 409 to 415 step 2 as rPart3_s6

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 415 to 421 step 2 as rPart3_s7

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 421 to 427 step 2 as rPart3_s8

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 427 to 433 step 2 as rPart3_s9

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 433 to 438 step 2 as rPart3_s10

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 438 to 443 step 2 as rPart3_s11

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 443 to 448 step 2 as rPart3_s12

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 448 to 453 step 2 as rPart3_s13

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 453 to 458 step 2 as rPart3_s14

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 458 to 463 step 2 as rPart3_s15

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 463 to 464 step 2 as rPart3_s16

theorem rPart3 : CertSideR3 pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 379 464 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16))))

end Collatz.RiseCapsR3.Cap8903.T025
