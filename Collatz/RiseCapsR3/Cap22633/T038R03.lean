import Collatz.RiseCapsR3.Cap22633.T038Tab
import Collatz.RiseCapsR3.Cap22633.T037R03

namespace Collatz.RiseCapsR3.Cap22633.T038
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1690 to 1765 step 37 as rPart3_s1

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1765 to 1840 step 37 as rPart3_s2

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1840 to 1915 step 37 as rPart3_s3

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1915 to 1990 step 37 as rPart3_s4

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1990 to 2065 step 37 as rPart3_s5

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 2065 to 2140 step 37 as rPart3_s6

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 2140 to 2215 step 37 as rPart3_s7

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 2215 to 2290 step 37 as rPart3_s8

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 2290 to 2365 step 37 as rPart3_s9

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 2365 to 2440 step 37 as rPart3_s10

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 2440 to 2515 step 37 as rPart3_s11

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 2515 to 2518 step 37 as rPart3_s12

theorem rPart3 : CertSideR3 pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 1690 2518 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)))

end Collatz.RiseCapsR3.Cap22633.T038
