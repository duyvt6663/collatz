import Collatz.RiseCapsR3.Cap22633.T054Tab
import Collatz.RiseCapsR3.Cap22633.T053R04

namespace Collatz.RiseCapsR3.Cap22633.T054
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 564 to 582 step 5 as rPart4_s1

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 582 to 600 step 5 as rPart4_s2

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 600 to 618 step 5 as rPart4_s3

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 618 to 636 step 5 as rPart4_s4

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 636 to 654 step 5 as rPart4_s5

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 654 to 672 step 5 as rPart4_s6

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 672 to 690 step 5 as rPart4_s7

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 690 to 708 step 5 as rPart4_s8

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 708 to 726 step 5 as rPart4_s9

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 726 to 744 step 5 as rPart4_s10

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 744 to 752 step 5 as rPart4_s11

theorem rPart4 : CertSideR3 pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 564 752 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) rPart4_s11))

end Collatz.RiseCapsR3.Cap22633.T054
