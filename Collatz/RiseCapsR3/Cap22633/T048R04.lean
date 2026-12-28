import Collatz.RiseCapsR3.Cap22633.T048Tab
import Collatz.RiseCapsR3.Cap22633.T047R05

namespace Collatz.RiseCapsR3.Cap22633.T048
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1323 to 1341 step 8 as rPart4_s1

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1341 to 1359 step 8 as rPart4_s2

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1359 to 1377 step 8 as rPart4_s3

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1377 to 1395 step 8 as rPart4_s4

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1395 to 1413 step 8 as rPart4_s5

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1413 to 1431 step 8 as rPart4_s6

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1431 to 1449 step 8 as rPart4_s7

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1449 to 1467 step 8 as rPart4_s8

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1467 to 1485 step 8 as rPart4_s9

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1485 to 1503 step 8 as rPart4_s10

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1503 to 1521 step 8 as rPart4_s11

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1521 to 1539 step 8 as rPart4_s12

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1539 to 1557 step 8 as rPart4_s13

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1557 to 1575 step 8 as rPart4_s14

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1575 to 1593 step 8 as rPart4_s15

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1593 to 1611 step 8 as rPart4_s16

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1611 to 1629 step 8 as rPart4_s17

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1629 to 1647 step 8 as rPart4_s18

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1647 to 1665 step 8 as rPart4_s19

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1665 to 1683 step 8 as rPart4_s20

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1683 to 1701 step 8 as rPart4_s21

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1701 to 1719 step 8 as rPart4_s22

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1719 to 1734 step 8 as rPart4_s23

theorem rPart4 : CertSideR3 pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 1323 1734 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) (CertSideR3.join rPart4_s19 rPart4_s20)) (CertSideR3.join (CertSideR3.join rPart4_s21 rPart4_s22) rPart4_s23)))

end Collatz.RiseCapsR3.Cap22633.T048
