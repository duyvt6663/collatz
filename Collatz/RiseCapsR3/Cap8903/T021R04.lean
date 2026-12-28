import Collatz.RiseCapsR3.Cap8903.T021Tab

namespace Collatz.RiseCapsR3.Cap8903.T021
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 1066 to 1099 step 16 as rPart4_s1

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 1099 to 1132 step 16 as rPart4_s2

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 1132 to 1165 step 16 as rPart4_s3

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 1165 to 1198 step 16 as rPart4_s4

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 1198 to 1231 step 16 as rPart4_s5

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 1231 to 1264 step 16 as rPart4_s6

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 1264 to 1297 step 16 as rPart4_s7

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 1297 to 1330 step 16 as rPart4_s8

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 1330 to 1363 step 16 as rPart4_s9

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 1363 to 1402 step 16 as rPart4_s10

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 1402 to 1419 step 23 as rPart4_s11

theorem rPart4 : CertSideR3 pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 1066 1419 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) rPart4_s11))

end Collatz.RiseCapsR3.Cap8903.T021
