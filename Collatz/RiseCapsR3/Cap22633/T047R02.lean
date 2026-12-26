import Collatz.RiseCapsR3.Cap22633.T047Tab

namespace Collatz.RiseCapsR3.Cap22633.T047
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 352 to 370 step 8 as rPart2_s1

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 370 to 388 step 8 as rPart2_s2

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 388 to 406 step 8 as rPart2_s3

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 406 to 424 step 8 as rPart2_s4

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 424 to 442 step 8 as rPart2_s5

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 442 to 460 step 8 as rPart2_s6

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 460 to 478 step 8 as rPart2_s7

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 478 to 496 step 8 as rPart2_s8

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 496 to 514 step 8 as rPart2_s9

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 514 to 532 step 8 as rPart2_s10

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 532 to 550 step 8 as rPart2_s11

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 550 to 568 step 8 as rPart2_s12

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 568 to 586 step 8 as rPart2_s13

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 586 to 604 step 8 as rPart2_s14

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 604 to 622 step 8 as rPart2_s15

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 622 to 640 step 8 as rPart2_s16

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 640 to 658 step 8 as rPart2_s17

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 658 to 676 step 8 as rPart2_s18

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 676 to 694 step 8 as rPart2_s19

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 694 to 704 step 8 as rPart2_s20

theorem rPart2 : CertSideR3 pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 352 704 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) (CertSideR3.join rPart2_s19 rPart2_s20)))

end Collatz.RiseCapsR3.Cap22633.T047
