import Collatz.RiseCapsR3.Cap22633.T029Tab
import Collatz.RiseCapsR3.Cap22633.T028R01

namespace Collatz.RiseCapsR3.Cap22633.T029
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 64 64 383 false 76 45 34 22 11301 3 from 0 to 109 step 37 as rPart1_s1

r3SideRPart pt 22633 22660 64 64 383 false 76 45 34 22 11301 3 from 109 to 184 step 37 as rPart1_s2

r3SideRPart pt 22633 22660 64 64 383 false 76 45 34 22 11301 3 from 184 to 259 step 37 as rPart1_s3

r3SideRPart pt 22633 22660 64 64 383 false 76 45 34 22 11301 3 from 259 to 334 step 37 as rPart1_s4

r3SideRPart pt 22633 22660 64 64 383 false 76 45 34 22 11301 3 from 334 to 409 step 37 as rPart1_s5

r3SideRPart pt 22633 22660 64 64 383 false 76 45 34 22 11301 3 from 409 to 484 step 37 as rPart1_s6

r3SideRPart pt 22633 22660 64 64 383 false 76 45 34 22 11301 3 from 484 to 559 step 37 as rPart1_s7

r3SideRPart pt 22633 22660 64 64 383 false 76 45 34 22 11301 3 from 559 to 634 step 37 as rPart1_s8

r3SideRPart pt 22633 22660 64 64 383 false 76 45 34 22 11301 3 from 634 to 709 step 37 as rPart1_s9

r3SideRPart pt 22633 22660 64 64 383 false 76 45 34 22 11301 3 from 709 to 784 step 37 as rPart1_s10

r3SideRPart pt 22633 22660 64 64 383 false 76 45 34 22 11301 3 from 784 to 859 step 37 as rPart1_s11

r3SideRPart pt 22633 22660 64 64 383 false 76 45 34 22 11301 3 from 859 to 934 step 37 as rPart1_s12

r3SideRPart pt 22633 22660 64 64 383 false 76 45 34 22 11301 3 from 934 to 966 step 37 as rPart1_s13

theorem rPart1 : CertSideR3 pt 22633 22660 64 64 383 false 76 45 34 22 11301 3 0 966 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) rPart1_s13))

end Collatz.RiseCapsR3.Cap22633.T029
