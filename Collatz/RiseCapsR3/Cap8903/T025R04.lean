import Collatz.RiseCapsR3.Cap8903.T025Tab

namespace Collatz.RiseCapsR3.Cap8903.T025
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 464 to 469 step 2 as rPart4_s1

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 469 to 474 step 2 as rPart4_s2

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 474 to 479 step 2 as rPart4_s3

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 479 to 484 step 2 as rPart4_s4

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 484 to 489 step 2 as rPart4_s5

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 489 to 494 step 2 as rPart4_s6

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 494 to 499 step 2 as rPart4_s7

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 499 to 504 step 2 as rPart4_s8

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 504 to 509 step 2 as rPart4_s9

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 509 to 515 step 2 as rPart4_s10

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 515 to 521 step 2 as rPart4_s11

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 521 to 527 step 2 as rPart4_s12

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 527 to 533 step 2 as rPart4_s13

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 533 to 539 step 2 as rPart4_s14

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 539 to 544 step 2 as rPart4_s15

theorem rPart4 : CertSideR3 pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 464 544 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) rPart4_s15)))

end Collatz.RiseCapsR3.Cap8903.T025
