import Collatz.RiseCapsR3.Cap5582.T017Tab
import Collatz.RiseCapsR3.Cap5582.T016R02

namespace Collatz.RiseCapsR3.Cap5582.T017
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 5582 5604 160 160 895 false 194 114 34 16 5441 7 from 0 to 68 step 16 as rPart1_s1

r3SideRPart pt 5582 5604 160 160 895 false 194 114 34 16 5441 7 from 68 to 101 step 16 as rPart1_s2

r3SideRPart pt 5582 5604 160 160 895 false 194 114 34 16 5441 7 from 101 to 134 step 16 as rPart1_s3

r3SideRPart pt 5582 5604 160 160 895 false 194 114 34 16 5441 7 from 134 to 167 step 16 as rPart1_s4

r3SideRPart pt 5582 5604 160 160 895 false 194 114 34 16 5441 7 from 167 to 200 step 16 as rPart1_s5

r3SideRPart pt 5582 5604 160 160 895 false 194 114 34 16 5441 7 from 200 to 233 step 16 as rPart1_s6

r3SideRPart pt 5582 5604 160 160 895 false 194 114 34 16 5441 7 from 233 to 266 step 16 as rPart1_s7

r3SideRPart pt 5582 5604 160 160 895 false 194 114 34 16 5441 7 from 266 to 299 step 16 as rPart1_s8

r3SideRPart pt 5582 5604 160 160 895 false 194 114 34 16 5441 7 from 299 to 332 step 16 as rPart1_s9

r3SideRPart pt 5582 5604 160 160 895 false 194 114 34 16 5441 7 from 332 to 365 step 16 as rPart1_s10

r3SideRPart pt 5582 5604 160 160 895 false 194 114 34 16 5441 7 from 365 to 375 step 16 as rPart1_s11

theorem rPart1 : CertSideR3 pt 5582 5604 160 160 895 false 194 114 34 16 5441 7 0 375 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap5582.T017
