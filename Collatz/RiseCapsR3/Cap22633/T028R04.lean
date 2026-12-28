import Collatz.RiseCapsR3.Cap22633.T028Tab

namespace Collatz.RiseCapsR3.Cap22633.T028
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 2793 to 2868 step 24 as rPart4_s1

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 2868 to 2943 step 24 as rPart4_s2

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 2943 to 3018 step 24 as rPart4_s3

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 3018 to 3093 step 24 as rPart4_s4

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 3093 to 3168 step 24 as rPart4_s5

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 3168 to 3243 step 24 as rPart4_s6

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 3243 to 3318 step 24 as rPart4_s7

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 3318 to 3393 step 24 as rPart4_s8

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 3393 to 3468 step 24 as rPart4_s9

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 3468 to 3543 step 24 as rPart4_s10

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 3543 to 3618 step 24 as rPart4_s11

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 3618 to 3697 step 24 as rPart4_s12

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 3697 to 3784 step 33 as rPart4_s13

theorem rPart4 : CertSideR3 pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 2793 3784 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) rPart4_s13))

end Collatz.RiseCapsR3.Cap22633.T028
