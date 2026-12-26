import Collatz.RiseCapsR3.Cap22633.T053Tab

namespace Collatz.RiseCapsR3.Cap22633.T053
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 576 to 594 step 8 as rPart4_s1

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 594 to 612 step 8 as rPart4_s2

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 612 to 630 step 8 as rPart4_s3

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 630 to 648 step 8 as rPart4_s4

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 648 to 666 step 8 as rPart4_s5

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 666 to 684 step 8 as rPart4_s6

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 684 to 702 step 8 as rPart4_s7

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 702 to 720 step 8 as rPart4_s8

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 720 to 738 step 8 as rPart4_s9

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 738 to 756 step 8 as rPart4_s10

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 from 756 to 768 step 8 as rPart4_s11

theorem rPart4 : CertSideR3 pt 22633 22660 6912 384 1791 false 4598 2690 34 4339 8178 5 576 768 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) rPart4_s11))

end Collatz.RiseCapsR3.Cap22633.T053
