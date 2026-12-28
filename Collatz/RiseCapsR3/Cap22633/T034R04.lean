import Collatz.RiseCapsR3.Cap22633.T034Tab

namespace Collatz.RiseCapsR3.Cap22633.T034
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 2766 to 2841 step 23 as rPart4_s1

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 2841 to 2916 step 23 as rPart4_s2

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 2916 to 2991 step 23 as rPart4_s3

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 2991 to 3066 step 23 as rPart4_s4

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 3066 to 3141 step 23 as rPart4_s5

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 3141 to 3216 step 23 as rPart4_s6

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 3216 to 3291 step 23 as rPart4_s7

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 3291 to 3366 step 23 as rPart4_s8

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 3366 to 3441 step 23 as rPart4_s9

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 3441 to 3516 step 23 as rPart4_s10

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 3516 to 3591 step 23 as rPart4_s11

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 3591 to 3666 step 23 as rPart4_s12

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 3666 to 3688 step 23 as rPart4_s13

theorem rPart4 : CertSideR3 pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 2766 3688 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) rPart4_s13))

end Collatz.RiseCapsR3.Cap22633.T034
