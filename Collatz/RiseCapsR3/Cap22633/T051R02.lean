import Collatz.RiseCapsR3.Cap22633.T051Tab
import Collatz.RiseCapsR3.Cap22633.T050R03

namespace Collatz.RiseCapsR3.Cap22633.T051
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 328 to 346 step 5 as rPart2_s1

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 346 to 364 step 5 as rPart2_s2

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 364 to 382 step 5 as rPart2_s3

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 382 to 400 step 5 as rPart2_s4

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 400 to 418 step 5 as rPart2_s5

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 418 to 436 step 5 as rPart2_s6

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 436 to 454 step 5 as rPart2_s7

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 454 to 472 step 5 as rPart2_s8

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 472 to 490 step 5 as rPart2_s9

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 490 to 508 step 5 as rPart2_s10

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 508 to 526 step 5 as rPart2_s11

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 526 to 544 step 5 as rPart2_s12

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 544 to 562 step 5 as rPart2_s13

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 562 to 580 step 5 as rPart2_s14

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 580 to 598 step 5 as rPart2_s15

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 598 to 616 step 5 as rPart2_s16

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 616 to 634 step 5 as rPart2_s17

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 634 to 652 step 5 as rPart2_s18

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 from 652 to 656 step 5 as rPart2_s19

theorem rPart2 : CertSideR3 pt 22633 22660 3840 384 1791 false 2658 1555 34 9651 18812 7 328 656 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) rPart2_s19))

end Collatz.RiseCapsR3.Cap22633.T051
