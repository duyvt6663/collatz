import Collatz.RiseCapsR3.Cap22633.T037Tab

namespace Collatz.RiseCapsR3.Cap22633.T037
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 3132 to 3207 step 37 as rPart4_s1

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 3207 to 3282 step 37 as rPart4_s2

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 3282 to 3357 step 37 as rPart4_s3

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 3357 to 3432 step 37 as rPart4_s4

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 3432 to 3507 step 37 as rPart4_s5

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 3507 to 3582 step 37 as rPart4_s6

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 3582 to 3657 step 37 as rPart4_s7

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 3657 to 3732 step 37 as rPart4_s8

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 3732 to 3807 step 37 as rPart4_s9

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 3807 to 3882 step 37 as rPart4_s10

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 3882 to 3957 step 37 as rPart4_s11

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 3957 to 4032 step 37 as rPart4_s12

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 4032 to 4107 step 37 as rPart4_s13

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 4107 to 4168 step 37 as rPart4_s14

theorem rPart4 : CertSideR3 pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 3132 4168 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join rPart4_s13 rPart4_s14)))

end Collatz.RiseCapsR3.Cap22633.T037
