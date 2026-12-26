import Collatz.RiseCapsR3.Cap22633.T045Tab
import Collatz.RiseCapsR3.Cap22633.T045R01

namespace Collatz.RiseCapsR3.Cap22633.T045
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1420 to 1438 step 8 as rPart5_s1

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1438 to 1456 step 8 as rPart5_s2

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1456 to 1474 step 8 as rPart5_s3

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1474 to 1492 step 8 as rPart5_s4

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1492 to 1510 step 8 as rPart5_s5

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1510 to 1528 step 8 as rPart5_s6

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1528 to 1546 step 8 as rPart5_s7

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1546 to 1564 step 8 as rPart5_s8

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1564 to 1582 step 8 as rPart5_s9

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1582 to 1600 step 8 as rPart5_s10

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1600 to 1618 step 8 as rPart5_s11

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1618 to 1636 step 8 as rPart5_s12

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1636 to 1654 step 8 as rPart5_s13

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1654 to 1672 step 8 as rPart5_s14

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1672 to 1691 step 8 as rPart5_s15

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1691 to 1712 step 9 as rPart5_s16

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1712 to 1736 step 10 as rPart5_s17

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1736 to 1764 step 12 as rPart5_s18

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1764 to 1799 step 15 as rPart5_s19

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1799 to 1853 step 20 as rPart5_s20

theorem rPart5 : CertSideR3 pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 1420 1853 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s1 rPart5_s2) (CertSideR3.join rPart5_s3 rPart5_s4)) (CertSideR3.join (CertSideR3.join rPart5_s5 rPart5_s6) (CertSideR3.join rPart5_s7 rPart5_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s9 rPart5_s10) (CertSideR3.join rPart5_s11 rPart5_s12)) (CertSideR3.join (CertSideR3.join rPart5_s13 rPart5_s14) (CertSideR3.join rPart5_s15 rPart5_s16)))) (CertSideR3.join (CertSideR3.join rPart5_s17 rPart5_s18) (CertSideR3.join rPart5_s19 rPart5_s20)))

end Collatz.RiseCapsR3.Cap22633.T045
