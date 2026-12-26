import Collatz.RiseCapsR3.Cap22633.T038Tab

namespace Collatz.RiseCapsR3.Cap22633.T038
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 2518 to 2593 step 37 as rPart4_s1

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 2593 to 2668 step 37 as rPart4_s2

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 2668 to 2743 step 37 as rPart4_s3

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 2743 to 2818 step 37 as rPart4_s4

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 2818 to 2893 step 37 as rPart4_s5

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 2893 to 2968 step 37 as rPart4_s6

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 2968 to 3043 step 37 as rPart4_s7

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 3043 to 3118 step 37 as rPart4_s8

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 3118 to 3193 step 37 as rPart4_s9

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 3193 to 3268 step 37 as rPart4_s10

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 3268 to 3343 step 37 as rPart4_s11

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 3343 to 3344 step 37 as rPart4_s12

theorem rPart4 : CertSideR3 pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 2518 3344 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)))

end Collatz.RiseCapsR3.Cap22633.T038
