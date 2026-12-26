import Collatz.RiseCapsR3.Cap22633.T043Tab
import Collatz.RiseCapsR3.Cap22633.T043R01

namespace Collatz.RiseCapsR3.Cap22633.T043
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1324 to 1342 step 8 as rPart5_s1

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1342 to 1360 step 8 as rPart5_s2

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1360 to 1378 step 8 as rPart5_s3

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1378 to 1396 step 8 as rPart5_s4

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1396 to 1414 step 8 as rPart5_s5

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1414 to 1432 step 8 as rPart5_s6

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1432 to 1450 step 8 as rPart5_s7

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1450 to 1468 step 8 as rPart5_s8

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1468 to 1486 step 8 as rPart5_s9

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1486 to 1504 step 8 as rPart5_s10

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1504 to 1522 step 8 as rPart5_s11

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1522 to 1540 step 8 as rPart5_s12

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1540 to 1558 step 8 as rPart5_s13

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1558 to 1576 step 8 as rPart5_s14

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1576 to 1594 step 8 as rPart5_s15

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1594 to 1612 step 8 as rPart5_s16

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1612 to 1630 step 8 as rPart5_s17

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1630 to 1648 step 8 as rPart5_s18

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1648 to 1655 step 8 as rPart5_s19

theorem rPart5 : CertSideR3 pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 1324 1655 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s1 rPart5_s2) (CertSideR3.join rPart5_s3 rPart5_s4)) (CertSideR3.join (CertSideR3.join rPart5_s5 rPart5_s6) (CertSideR3.join rPart5_s7 rPart5_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s9 rPart5_s10) (CertSideR3.join rPart5_s11 rPart5_s12)) (CertSideR3.join (CertSideR3.join rPart5_s13 rPart5_s14) (CertSideR3.join rPart5_s15 rPart5_s16)))) (CertSideR3.join (CertSideR3.join rPart5_s17 rPart5_s18) rPart5_s19))

end Collatz.RiseCapsR3.Cap22633.T043
