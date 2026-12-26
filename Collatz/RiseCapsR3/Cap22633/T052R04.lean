import Collatz.RiseCapsR3.Cap22633.T052Tab

namespace Collatz.RiseCapsR3.Cap22633.T052
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 672 to 690 step 8 as rPart4_s1

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 690 to 708 step 8 as rPart4_s2

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 708 to 726 step 8 as rPart4_s3

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 726 to 744 step 8 as rPart4_s4

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 744 to 762 step 8 as rPart4_s5

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 762 to 780 step 8 as rPart4_s6

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 780 to 798 step 8 as rPart4_s7

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 798 to 816 step 8 as rPart4_s8

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 816 to 834 step 8 as rPart4_s9

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 834 to 852 step 8 as rPart4_s10

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 852 to 864 step 8 as rPart4_s11

theorem rPart4 : CertSideR3 pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 672 864 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) rPart4_s11))

end Collatz.RiseCapsR3.Cap22633.T052
