import Collatz.RiseCapsR3.Cap22633.T031Tab

namespace Collatz.RiseCapsR3.Cap22633.T031
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 2830 to 2905 step 37 as rPart4_s1

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 2905 to 2980 step 37 as rPart4_s2

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 2980 to 3055 step 37 as rPart4_s3

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 3055 to 3130 step 37 as rPart4_s4

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 3130 to 3205 step 37 as rPart4_s5

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 3205 to 3280 step 37 as rPart4_s6

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 3280 to 3355 step 37 as rPart4_s7

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 3355 to 3430 step 37 as rPart4_s8

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 3430 to 3505 step 37 as rPart4_s9

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 3505 to 3580 step 37 as rPart4_s10

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 3580 to 3655 step 37 as rPart4_s11

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 3655 to 3730 step 37 as rPart4_s12

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 3730 to 3760 step 37 as rPart4_s13

theorem rPart4 : CertSideR3 pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 2830 3760 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) rPart4_s13))

end Collatz.RiseCapsR3.Cap22633.T031
