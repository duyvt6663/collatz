import Collatz.RiseCapsR3.Cap8903.T020Tab
import Collatz.RiseCapsR3.Cap8903.T019R02

namespace Collatz.RiseCapsR3.Cap8903.T020
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 383 to 416 step 16 as rPart2_s1

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 416 to 449 step 16 as rPart2_s2

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 449 to 482 step 16 as rPart2_s3

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 482 to 515 step 16 as rPart2_s4

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 515 to 548 step 16 as rPart2_s5

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 548 to 581 step 16 as rPart2_s6

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 581 to 614 step 16 as rPart2_s7

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 614 to 647 step 16 as rPart2_s8

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 647 to 680 step 16 as rPart2_s9

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 680 to 713 step 16 as rPart2_s10

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 713 to 726 step 16 as rPart2_s11

theorem rPart2 : CertSideR3 pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 383 726 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap8903.T020
