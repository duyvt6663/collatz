import Collatz.RiseCapsR3.Cap8903.T021Tab
import Collatz.RiseCapsR3.Cap8903.T020R01

namespace Collatz.RiseCapsR3.Cap8903.T021
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 0 to 72 step 17 as rPart1_s1

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 72 to 105 step 16 as rPart1_s2

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 105 to 138 step 16 as rPart1_s3

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 138 to 171 step 16 as rPart1_s4

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 171 to 204 step 16 as rPart1_s5

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 204 to 237 step 16 as rPart1_s6

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 237 to 270 step 16 as rPart1_s7

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 270 to 303 step 16 as rPart1_s8

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 303 to 336 step 16 as rPart1_s9

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 336 to 369 step 16 as rPart1_s10

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 369 to 382 step 16 as rPart1_s11

theorem rPart1 : CertSideR3 pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 0 382 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap8903.T021
