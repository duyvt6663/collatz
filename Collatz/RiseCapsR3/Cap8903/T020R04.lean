import Collatz.RiseCapsR3.Cap8903.T020Tab

namespace Collatz.RiseCapsR3.Cap8903.T020
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 1069 to 1102 step 16 as rPart4_s1

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 1102 to 1135 step 16 as rPart4_s2

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 1135 to 1168 step 16 as rPart4_s3

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 1168 to 1201 step 16 as rPart4_s4

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 1201 to 1234 step 16 as rPart4_s5

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 1234 to 1267 step 16 as rPart4_s6

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 1267 to 1300 step 16 as rPart4_s7

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 1300 to 1333 step 16 as rPart4_s8

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 1333 to 1367 step 16 as rPart4_s9

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 1367 to 1416 step 18 as rPart4_s10

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 1416 to 1458 step 34 as rPart4_s11

theorem rPart4 : CertSideR3 pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 1069 1458 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) rPart4_s11))

end Collatz.RiseCapsR3.Cap8903.T020
