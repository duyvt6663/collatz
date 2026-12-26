import Collatz.RiseCapsR3.Cap22633.T053Tab
import Collatz.RiseCapsR3.Cap22633.T052R02

namespace Collatz.RiseCapsR3.Cap22633.T053
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 192 to 210 step 8 as rPart2_s1

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 210 to 228 step 8 as rPart2_s2

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 228 to 246 step 8 as rPart2_s3

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 246 to 264 step 8 as rPart2_s4

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 264 to 282 step 8 as rPart2_s5

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 282 to 300 step 8 as rPart2_s6

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 300 to 318 step 8 as rPart2_s7

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 318 to 336 step 8 as rPart2_s8

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 336 to 354 step 8 as rPart2_s9

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 354 to 372 step 8 as rPart2_s10

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 372 to 384 step 8 as rPart2_s11

theorem rPart2 : CertSideR3 pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 192 384 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap22633.T053
