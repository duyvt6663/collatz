import Collatz.RiseCapsR3.Cap22633.T049Tab
import Collatz.RiseCapsR3.Cap22633.T048R01

namespace Collatz.RiseCapsR3.Cap22633.T049
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 338 to 356 step 8 as rPart2_s1

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 356 to 374 step 8 as rPart2_s2

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 374 to 392 step 8 as rPart2_s3

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 392 to 410 step 8 as rPart2_s4

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 410 to 428 step 8 as rPart2_s5

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 428 to 446 step 8 as rPart2_s6

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 446 to 464 step 8 as rPart2_s7

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 464 to 482 step 8 as rPart2_s8

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 482 to 500 step 8 as rPart2_s9

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 500 to 518 step 8 as rPart2_s10

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 518 to 536 step 8 as rPart2_s11

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 536 to 554 step 8 as rPart2_s12

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 554 to 572 step 8 as rPart2_s13

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 572 to 590 step 8 as rPart2_s14

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 590 to 608 step 8 as rPart2_s15

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 608 to 626 step 8 as rPart2_s16

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 626 to 644 step 8 as rPart2_s17

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 644 to 662 step 8 as rPart2_s18

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 662 to 676 step 8 as rPart2_s19

theorem rPart2 : CertSideR3 pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 338 676 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) rPart2_s19))

end Collatz.RiseCapsR3.Cap22633.T049
