import Collatz.RiseCapsR3.Cap8903.T020Tab
import Collatz.RiseCapsR3.Cap8903.T019R01

namespace Collatz.RiseCapsR3.Cap8903.T020
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 0 to 73 step 17 as rPart1_s1

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 73 to 106 step 16 as rPart1_s2

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 106 to 139 step 16 as rPart1_s3

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 139 to 172 step 16 as rPart1_s4

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 172 to 205 step 16 as rPart1_s5

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 205 to 238 step 16 as rPart1_s6

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 238 to 271 step 16 as rPart1_s7

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 271 to 304 step 16 as rPart1_s8

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 304 to 337 step 16 as rPart1_s9

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 337 to 370 step 16 as rPart1_s10

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 370 to 383 step 16 as rPart1_s11

theorem rPart1 : CertSideR3 pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 0 383 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap8903.T020
