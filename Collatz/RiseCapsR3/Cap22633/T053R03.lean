import Collatz.RiseCapsR3.Cap22633.T053Tab
import Collatz.RiseCapsR3.Cap22633.T052R03

namespace Collatz.RiseCapsR3.Cap22633.T053
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 384 to 402 step 8 as rPart3_s1

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 402 to 420 step 8 as rPart3_s2

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 420 to 438 step 8 as rPart3_s3

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 438 to 456 step 8 as rPart3_s4

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 456 to 474 step 8 as rPart3_s5

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 474 to 492 step 8 as rPart3_s6

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 492 to 510 step 8 as rPart3_s7

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 510 to 528 step 8 as rPart3_s8

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 528 to 546 step 8 as rPart3_s9

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 546 to 564 step 8 as rPart3_s10

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 564 to 576 step 8 as rPart3_s11

theorem rPart3 : CertSideR3 pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 384 576 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) rPart3_s11))

end Collatz.RiseCapsR3.Cap22633.T053
