import Collatz.RiseCapsR3.Cap22633.T062Tab

namespace Collatz.RiseCapsR3.Cap22633.T062
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 502 to 514 step 5 as rPart3_s1

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 514 to 526 step 5 as rPart3_s2

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 526 to 538 step 5 as rPart3_s3

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 538 to 550 step 5 as rPart3_s4

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 550 to 562 step 5 as rPart3_s5

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 562 to 574 step 5 as rPart3_s6

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 574 to 586 step 5 as rPart3_s7

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 586 to 598 step 5 as rPart3_s8

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 598 to 610 step 5 as rPart3_s9

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 610 to 622 step 5 as rPart3_s10

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 622 to 634 step 5 as rPart3_s11

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 634 to 646 step 5 as rPart3_s12

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 646 to 658 step 5 as rPart3_s13

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 658 to 670 step 5 as rPart3_s14

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 670 to 682 step 5 as rPart3_s15

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 682 to 694 step 5 as rPart3_s16

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 694 to 706 step 5 as rPart3_s17

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 706 to 718 step 5 as rPart3_s18

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 718 to 730 step 5 as rPart3_s19

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 730 to 742 step 5 as rPart3_s20

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 742 to 753 step 5 as rPart3_s21

theorem rPart3 : CertSideR3 pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 502 753 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)) rPart3_s21))

end Collatz.RiseCapsR3.Cap22633.T062
