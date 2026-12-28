import Collatz.RiseCapsR3.Cap22633.T032Tab

namespace Collatz.RiseCapsR3.Cap22633.T032
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 2790 to 2865 step 24 as rPart4_s1

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 2865 to 2940 step 24 as rPart4_s2

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 2940 to 3015 step 24 as rPart4_s3

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 3015 to 3090 step 24 as rPart4_s4

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 3090 to 3165 step 24 as rPart4_s5

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 3165 to 3240 step 24 as rPart4_s6

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 3240 to 3315 step 24 as rPart4_s7

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 3315 to 3390 step 24 as rPart4_s8

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 3390 to 3465 step 24 as rPart4_s9

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 3465 to 3540 step 24 as rPart4_s10

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 3540 to 3615 step 24 as rPart4_s11

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 3615 to 3691 step 24 as rPart4_s12

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 3691 to 3731 step 27 as rPart4_s13

theorem rPart4 : CertSideR3 pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 2790 3731 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) rPart4_s13))

end Collatz.RiseCapsR3.Cap22633.T032
