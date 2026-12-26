import Collatz.RiseCapsR3.Cap8903.T027Tab

namespace Collatz.RiseCapsR3.Cap8903.T027
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 428 to 434 step 2 as rPart4_s1

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 434 to 440 step 2 as rPart4_s2

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 440 to 446 step 2 as rPart4_s3

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 446 to 452 step 2 as rPart4_s4

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 452 to 458 step 2 as rPart4_s5

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 458 to 464 step 2 as rPart4_s6

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 464 to 470 step 2 as rPart4_s7

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 470 to 476 step 2 as rPart4_s8

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 476 to 482 step 2 as rPart4_s9

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 482 to 488 step 2 as rPart4_s10

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 488 to 494 step 2 as rPart4_s11

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 494 to 500 step 2 as rPart4_s12

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 500 to 506 step 2 as rPart4_s13

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 506 to 512 step 2 as rPart4_s14

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 512 to 518 step 2 as rPart4_s15

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 518 to 525 step 3 as rPart4_s16

theorem rPart4 : CertSideR3 pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 428 525 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16))))

end Collatz.RiseCapsR3.Cap8903.T027
