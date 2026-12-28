import Collatz.RiseCapsR3.Cap22633.T052Tab
import Collatz.RiseCapsR3.Cap22633.T051R03

namespace Collatz.RiseCapsR3.Cap22633.T052
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 478 to 496 step 8 as rPart3_s1

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 496 to 514 step 8 as rPart3_s2

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 514 to 532 step 8 as rPart3_s3

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 532 to 550 step 8 as rPart3_s4

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 550 to 568 step 8 as rPart3_s5

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 568 to 586 step 8 as rPart3_s6

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 586 to 604 step 8 as rPart3_s7

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 604 to 622 step 8 as rPart3_s8

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 622 to 640 step 8 as rPart3_s9

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 640 to 658 step 8 as rPart3_s10

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 658 to 672 step 8 as rPart3_s11

theorem rPart3 : CertSideR3 pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 478 672 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) rPart3_s11))

end Collatz.RiseCapsR3.Cap22633.T052
