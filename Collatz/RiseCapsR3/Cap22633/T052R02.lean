import Collatz.RiseCapsR3.Cap22633.T052Tab
import Collatz.RiseCapsR3.Cap22633.T051R02

namespace Collatz.RiseCapsR3.Cap22633.T052
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 284 to 302 step 8 as rPart2_s1

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 302 to 320 step 8 as rPart2_s2

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 320 to 338 step 8 as rPart2_s3

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 338 to 356 step 8 as rPart2_s4

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 356 to 374 step 8 as rPart2_s5

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 374 to 392 step 8 as rPart2_s6

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 392 to 410 step 8 as rPart2_s7

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 410 to 428 step 8 as rPart2_s8

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 428 to 446 step 8 as rPart2_s9

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 446 to 464 step 8 as rPart2_s10

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 464 to 478 step 8 as rPart2_s11

theorem rPart2 : CertSideR3 pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 284 478 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap22633.T052
