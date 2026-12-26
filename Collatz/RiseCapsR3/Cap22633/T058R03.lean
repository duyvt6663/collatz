import Collatz.RiseCapsR3.Cap22633.T058Tab
import Collatz.RiseCapsR3.Cap22633.T057R03

namespace Collatz.RiseCapsR3.Cap22633.T058
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 438 to 450 step 5 as rPart3_s1

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 450 to 462 step 5 as rPart3_s2

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 462 to 474 step 5 as rPart3_s3

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 474 to 486 step 5 as rPart3_s4

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 486 to 498 step 5 as rPart3_s5

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 498 to 510 step 5 as rPart3_s6

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 510 to 522 step 5 as rPart3_s7

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 522 to 534 step 5 as rPart3_s8

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 534 to 546 step 5 as rPart3_s9

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 546 to 558 step 5 as rPart3_s10

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 558 to 570 step 5 as rPart3_s11

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 570 to 582 step 5 as rPart3_s12

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 582 to 594 step 5 as rPart3_s13

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 594 to 606 step 5 as rPart3_s14

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 606 to 618 step 5 as rPart3_s15

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 618 to 630 step 5 as rPart3_s16

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 630 to 642 step 5 as rPart3_s17

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 642 to 654 step 5 as rPart3_s18

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 654 to 657 step 5 as rPart3_s19

theorem rPart3 : CertSideR3 pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 438 657 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) rPart3_s19))

end Collatz.RiseCapsR3.Cap22633.T058
