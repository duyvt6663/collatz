import Collatz.RiseCapsR3.Cap22633.T032Tab
import Collatz.RiseCapsR3.Cap22633.T031R03

namespace Collatz.RiseCapsR3.Cap22633.T032
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 1860 to 1935 step 24 as rPart3_s1

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 1935 to 2010 step 24 as rPart3_s2

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 2010 to 2085 step 24 as rPart3_s3

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 2085 to 2160 step 24 as rPart3_s4

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 2160 to 2235 step 24 as rPart3_s5

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 2235 to 2310 step 24 as rPart3_s6

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 2310 to 2385 step 24 as rPart3_s7

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 2385 to 2460 step 24 as rPart3_s8

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 2460 to 2535 step 24 as rPart3_s9

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 2535 to 2610 step 24 as rPart3_s10

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 2610 to 2685 step 24 as rPart3_s11

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 2685 to 2760 step 24 as rPart3_s12

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 2760 to 2790 step 24 as rPart3_s13

theorem rPart3 : CertSideR3 pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 1860 2790 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) rPart3_s13))

end Collatz.RiseCapsR3.Cap22633.T032
