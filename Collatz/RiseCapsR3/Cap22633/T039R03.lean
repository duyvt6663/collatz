import Collatz.RiseCapsR3.Cap22633.T039Tab
import Collatz.RiseCapsR3.Cap22633.T038R03

namespace Collatz.RiseCapsR3.Cap22633.T039
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 1652 to 1727 step 37 as rPart3_s1

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 1727 to 1802 step 37 as rPart3_s2

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 1802 to 1877 step 37 as rPart3_s3

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 1877 to 1952 step 37 as rPart3_s4

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 1952 to 2027 step 37 as rPart3_s5

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 2027 to 2102 step 37 as rPart3_s6

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 2102 to 2177 step 37 as rPart3_s7

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 2177 to 2252 step 37 as rPart3_s8

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 2252 to 2327 step 37 as rPart3_s9

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 2327 to 2402 step 37 as rPart3_s10

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 2402 to 2477 step 37 as rPart3_s11

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 2477 to 2478 step 37 as rPart3_s12

theorem rPart3 : CertSideR3 pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 1652 2478 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)))

end Collatz.RiseCapsR3.Cap22633.T039
