import Collatz.RiseCapsR3.Cap22633.T047Tab
import Collatz.RiseCapsR3.Cap22633.T047R01

namespace Collatz.RiseCapsR3.Cap22633.T047
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1408 to 1426 step 8 as rPart5_s1

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1426 to 1444 step 8 as rPart5_s2

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1444 to 1462 step 8 as rPart5_s3

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1462 to 1480 step 8 as rPart5_s4

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1480 to 1498 step 8 as rPart5_s5

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1498 to 1516 step 8 as rPart5_s6

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1516 to 1534 step 8 as rPart5_s7

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1534 to 1552 step 8 as rPart5_s8

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1552 to 1570 step 8 as rPart5_s9

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1570 to 1588 step 8 as rPart5_s10

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1588 to 1606 step 8 as rPart5_s11

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1606 to 1624 step 8 as rPart5_s12

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1624 to 1642 step 8 as rPart5_s13

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1642 to 1660 step 8 as rPart5_s14

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1660 to 1678 step 8 as rPart5_s15

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1678 to 1696 step 8 as rPart5_s16

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1696 to 1714 step 8 as rPart5_s17

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1714 to 1734 step 9 as rPart5_s18

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1734 to 1756 step 10 as rPart5_s19

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1756 to 1767 step 11 as rPart5_s20

theorem rPart5 : CertSideR3 pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 1408 1767 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s1 rPart5_s2) (CertSideR3.join rPart5_s3 rPart5_s4)) (CertSideR3.join (CertSideR3.join rPart5_s5 rPart5_s6) (CertSideR3.join rPart5_s7 rPart5_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s9 rPart5_s10) (CertSideR3.join rPart5_s11 rPart5_s12)) (CertSideR3.join (CertSideR3.join rPart5_s13 rPart5_s14) (CertSideR3.join rPart5_s15 rPart5_s16)))) (CertSideR3.join (CertSideR3.join rPart5_s17 rPart5_s18) (CertSideR3.join rPart5_s19 rPart5_s20)))

end Collatz.RiseCapsR3.Cap22633.T047
