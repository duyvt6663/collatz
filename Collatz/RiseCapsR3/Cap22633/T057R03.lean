import Collatz.RiseCapsR3.Cap22633.T057Tab
import Collatz.RiseCapsR3.Cap22633.T056R03

namespace Collatz.RiseCapsR3.Cap22633.T057
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 532 to 544 step 3 as rPart3_s1

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 544 to 556 step 3 as rPart3_s2

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 556 to 568 step 3 as rPart3_s3

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 568 to 580 step 3 as rPart3_s4

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 580 to 592 step 3 as rPart3_s5

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 592 to 604 step 3 as rPart3_s6

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 604 to 616 step 3 as rPart3_s7

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 616 to 628 step 3 as rPart3_s8

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 628 to 640 step 3 as rPart3_s9

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 640 to 652 step 3 as rPart3_s10

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 652 to 664 step 3 as rPart3_s11

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 664 to 676 step 3 as rPart3_s12

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 676 to 688 step 3 as rPart3_s13

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 688 to 700 step 3 as rPart3_s14

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 700 to 712 step 3 as rPart3_s15

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 712 to 724 step 3 as rPart3_s16

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 724 to 736 step 3 as rPart3_s17

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 736 to 748 step 3 as rPart3_s18

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 748 to 760 step 3 as rPart3_s19

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 760 to 772 step 3 as rPart3_s20

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 772 to 784 step 3 as rPart3_s21

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 784 to 796 step 3 as rPart3_s22

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 796 to 798 step 3 as rPart3_s23

theorem rPart3 : CertSideR3 pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 532 798 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)) (CertSideR3.join (CertSideR3.join rPart3_s21 rPart3_s22) rPart3_s23)))

end Collatz.RiseCapsR3.Cap22633.T057
