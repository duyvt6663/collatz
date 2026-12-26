import Collatz.RiseCapsR3.Cap8903.T022Tab
import Collatz.RiseCapsR3.Cap8903.T021R01

namespace Collatz.RiseCapsR3.Cap8903.T022
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 0 to 88 step 21 as rPart1_s1

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 88 to 125 step 16 as rPart1_s2

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 125 to 158 step 16 as rPart1_s3

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 158 to 191 step 16 as rPart1_s4

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 191 to 224 step 16 as rPart1_s5

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 224 to 257 step 16 as rPart1_s6

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 257 to 290 step 16 as rPart1_s7

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 290 to 323 step 16 as rPart1_s8

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 323 to 356 step 16 as rPart1_s9

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 356 to 389 step 16 as rPart1_s10

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 389 to 422 step 16 as rPart1_s11

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 422 to 455 step 16 as rPart1_s12

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 455 to 488 step 16 as rPart1_s13

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 488 to 521 step 16 as rPart1_s14

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 521 to 545 step 16 as rPart1_s15

theorem rPart1 : CertSideR3 pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 0 545 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) rPart1_s15)))

end Collatz.RiseCapsR3.Cap8903.T022
