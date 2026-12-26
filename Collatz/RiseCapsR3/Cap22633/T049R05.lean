import Collatz.RiseCapsR3.Cap22633.T049Tab
import Collatz.RiseCapsR3.Cap22633.T049R01

namespace Collatz.RiseCapsR3.Cap22633.T049
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1352 to 1370 step 8 as rPart5_s1

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1370 to 1388 step 8 as rPart5_s2

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1388 to 1406 step 8 as rPart5_s3

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1406 to 1424 step 8 as rPart5_s4

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1424 to 1442 step 8 as rPart5_s5

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1442 to 1460 step 8 as rPart5_s6

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1460 to 1478 step 8 as rPart5_s7

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1478 to 1496 step 8 as rPart5_s8

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1496 to 1514 step 8 as rPart5_s9

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1514 to 1532 step 8 as rPart5_s10

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1532 to 1550 step 8 as rPart5_s11

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1550 to 1568 step 8 as rPart5_s12

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1568 to 1586 step 8 as rPart5_s13

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1586 to 1604 step 8 as rPart5_s14

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1604 to 1622 step 8 as rPart5_s15

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1622 to 1640 step 8 as rPart5_s16

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1640 to 1658 step 8 as rPart5_s17

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1658 to 1676 step 8 as rPart5_s18

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1676 to 1690 step 8 as rPart5_s19

theorem rPart5 : CertSideR3 pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 1352 1690 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s1 rPart5_s2) (CertSideR3.join rPart5_s3 rPart5_s4)) (CertSideR3.join (CertSideR3.join rPart5_s5 rPart5_s6) (CertSideR3.join rPart5_s7 rPart5_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s9 rPart5_s10) (CertSideR3.join rPart5_s11 rPart5_s12)) (CertSideR3.join (CertSideR3.join rPart5_s13 rPart5_s14) (CertSideR3.join rPart5_s15 rPart5_s16)))) (CertSideR3.join (CertSideR3.join rPart5_s17 rPart5_s18) rPart5_s19))

end Collatz.RiseCapsR3.Cap22633.T049
