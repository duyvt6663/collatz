import Collatz.RiseCapsR3.Cap22633.T050Tab
import Collatz.RiseCapsR3.Cap22633.T049R04

namespace Collatz.RiseCapsR3.Cap22633.T050
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 393 to 411 step 8 as rPart2_s1

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 411 to 429 step 8 as rPart2_s2

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 429 to 447 step 8 as rPart2_s3

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 447 to 465 step 8 as rPart2_s4

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 465 to 483 step 8 as rPart2_s5

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 483 to 501 step 8 as rPart2_s6

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 501 to 519 step 8 as rPart2_s7

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 519 to 537 step 8 as rPart2_s8

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 537 to 555 step 8 as rPart2_s9

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 555 to 573 step 8 as rPart2_s10

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 573 to 591 step 8 as rPart2_s11

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 591 to 609 step 8 as rPart2_s12

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 609 to 627 step 8 as rPart2_s13

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 627 to 645 step 8 as rPart2_s14

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 645 to 663 step 8 as rPart2_s15

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 663 to 681 step 8 as rPart2_s16

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 681 to 699 step 8 as rPart2_s17

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 699 to 717 step 8 as rPart2_s18

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 717 to 721 step 8 as rPart2_s19

theorem rPart2 : CertSideR3 pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 393 721 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) rPart2_s19))

end Collatz.RiseCapsR3.Cap22633.T050
