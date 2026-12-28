import Collatz.RiseCapsR3.Cap8903.T025Tab
import Collatz.RiseCapsR3.Cap8903.T023R01

namespace Collatz.RiseCapsR3.Cap8903.T025
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 0 to 67 step 16 as rPart1_s1

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 67 to 95 step 11 as rPart1_s2

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 95 to 116 step 9 as rPart1_s3

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 116 to 134 step 8 as rPart1_s4

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 134 to 150 step 7 as rPart1_s5

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 150 to 164 step 6 as rPart1_s6

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 164 to 177 step 6 as rPart1_s7

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 177 to 189 step 5 as rPart1_s8

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 189 to 201 step 5 as rPart1_s9

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 201 to 212 step 5 as rPart1_s10

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 212 to 223 step 4 as rPart1_s11

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 223 to 233 step 4 as rPart1_s12

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 233 to 243 step 4 as rPart1_s13

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 243 to 252 step 4 as rPart1_s14

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 252 to 261 step 4 as rPart1_s15

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 from 261 to 268 step 4 as rPart1_s16

theorem rPart1 : CertSideR3 pt 8903 8929 1 896 896 true 558 327 34 19 3826 7 0 268 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16))))

end Collatz.RiseCapsR3.Cap8903.T025
