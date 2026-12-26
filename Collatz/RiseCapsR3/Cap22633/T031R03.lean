import Collatz.RiseCapsR3.Cap22633.T031Tab
import Collatz.RiseCapsR3.Cap22633.T030R03

namespace Collatz.RiseCapsR3.Cap22633.T031
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 1898 to 1973 step 37 as rPart3_s1

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 1973 to 2048 step 37 as rPart3_s2

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 2048 to 2123 step 37 as rPart3_s3

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 2123 to 2198 step 37 as rPart3_s4

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 2198 to 2273 step 37 as rPart3_s5

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 2273 to 2348 step 37 as rPart3_s6

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 2348 to 2423 step 37 as rPart3_s7

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 2423 to 2498 step 37 as rPart3_s8

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 2498 to 2573 step 37 as rPart3_s9

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 2573 to 2648 step 37 as rPart3_s10

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 2648 to 2723 step 37 as rPart3_s11

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 2723 to 2798 step 37 as rPart3_s12

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 2798 to 2830 step 37 as rPart3_s13

theorem rPart3 : CertSideR3 pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 1898 2830 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) rPart3_s13))

end Collatz.RiseCapsR3.Cap22633.T031
