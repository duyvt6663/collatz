import Collatz.RiseCapsR3.Cap8903.T019Tab
import Collatz.RiseCapsR3.Cap8903.Batch009

namespace Collatz.RiseCapsR3.Cap8903.T019
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 1068 to 1101 step 16 as rPart4_s1

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 1101 to 1134 step 16 as rPart4_s2

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 1134 to 1167 step 16 as rPart4_s3

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 1167 to 1200 step 16 as rPart4_s4

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 1200 to 1233 step 16 as rPart4_s5

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 1233 to 1266 step 16 as rPart4_s6

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 1266 to 1299 step 16 as rPart4_s7

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 1299 to 1332 step 16 as rPart4_s8

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 1332 to 1367 step 16 as rPart4_s9

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 1367 to 1420 step 19 as rPart4_s10

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 1420 to 1484 step 40 as rPart4_s11

theorem rPart4 : CertSideR3 pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 1068 1484 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) rPart4_s11))

end Collatz.RiseCapsR3.Cap8903.T019
