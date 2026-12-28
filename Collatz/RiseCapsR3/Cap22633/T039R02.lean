import Collatz.RiseCapsR3.Cap22633.T039Tab
import Collatz.RiseCapsR3.Cap22633.T038R02

namespace Collatz.RiseCapsR3.Cap22633.T039
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 826 to 901 step 37 as rPart2_s1

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 901 to 976 step 37 as rPart2_s2

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 976 to 1051 step 37 as rPart2_s3

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 1051 to 1126 step 37 as rPart2_s4

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 1126 to 1201 step 37 as rPart2_s5

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 1201 to 1276 step 37 as rPart2_s6

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 1276 to 1351 step 37 as rPart2_s7

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 1351 to 1426 step 37 as rPart2_s8

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 1426 to 1501 step 37 as rPart2_s9

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 1501 to 1576 step 37 as rPart2_s10

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 1576 to 1651 step 37 as rPart2_s11

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 1651 to 1652 step 37 as rPart2_s12

theorem rPart2 : CertSideR3 pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 826 1652 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)))

end Collatz.RiseCapsR3.Cap22633.T039
