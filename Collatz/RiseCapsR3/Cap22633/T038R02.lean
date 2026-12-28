import Collatz.RiseCapsR3.Cap22633.T038Tab
import Collatz.RiseCapsR3.Cap22633.T037R02

namespace Collatz.RiseCapsR3.Cap22633.T038
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 862 to 937 step 37 as rPart2_s1

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 937 to 1012 step 37 as rPart2_s2

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1012 to 1087 step 37 as rPart2_s3

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1087 to 1162 step 37 as rPart2_s4

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1162 to 1237 step 37 as rPart2_s5

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1237 to 1312 step 37 as rPart2_s6

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1312 to 1387 step 37 as rPart2_s7

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1387 to 1462 step 37 as rPart2_s8

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1462 to 1537 step 37 as rPart2_s9

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1537 to 1612 step 37 as rPart2_s10

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1612 to 1687 step 37 as rPart2_s11

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 from 1687 to 1690 step 37 as rPart2_s12

theorem rPart2 : CertSideR3 pt 22633 22660 2688 64 383 false 1732 1014 34 22 10053 3 862 1690 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)))

end Collatz.RiseCapsR3.Cap22633.T038
