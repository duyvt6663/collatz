import Collatz.RiseCapsR3.Cap22633.T039Tab

namespace Collatz.RiseCapsR3.Cap22633.T039
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 2478 to 2553 step 37 as rPart4_s1

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 2553 to 2628 step 37 as rPart4_s2

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 2628 to 2703 step 37 as rPart4_s3

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 2703 to 2778 step 37 as rPart4_s4

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 2778 to 2853 step 37 as rPart4_s5

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 2853 to 2928 step 37 as rPart4_s6

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 2928 to 3003 step 37 as rPart4_s7

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 3003 to 3078 step 37 as rPart4_s8

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 3078 to 3153 step 37 as rPart4_s9

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 3153 to 3228 step 37 as rPart4_s10

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 3228 to 3303 step 37 as rPart4_s11

r3SideRPart pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 from 3303 to 3304 step 37 as rPart4_s12

theorem rPart4 : CertSideR3 pt 22633 22660 2688 64 383 false 1732 1014 34 10054 19964 3 2478 3304 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)))

end Collatz.RiseCapsR3.Cap22633.T039
