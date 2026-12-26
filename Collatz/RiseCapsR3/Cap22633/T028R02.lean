import Collatz.RiseCapsR3.Cap22633.T028Tab
import Collatz.RiseCapsR3.Cap22633.T027R02

namespace Collatz.RiseCapsR3.Cap22633.T028
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 931 to 1006 step 37 as rPart2_s1

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 1006 to 1081 step 37 as rPart2_s2

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 1081 to 1156 step 37 as rPart2_s3

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 1156 to 1231 step 37 as rPart2_s4

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 1231 to 1306 step 37 as rPart2_s5

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 1306 to 1381 step 37 as rPart2_s6

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 1381 to 1456 step 37 as rPart2_s7

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 1456 to 1531 step 37 as rPart2_s8

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 1531 to 1606 step 37 as rPart2_s9

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 1606 to 1681 step 37 as rPart2_s10

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 1681 to 1756 step 37 as rPart2_s11

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 1756 to 1831 step 37 as rPart2_s12

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 1831 to 1862 step 37 as rPart2_s13

theorem rPart2 : CertSideR3 pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 931 1862 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) rPart2_s13))

end Collatz.RiseCapsR3.Cap22633.T028
