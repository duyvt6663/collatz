import Collatz.RiseCapsR3.Cap22633.T061Tab
import Collatz.RiseCapsR3.Cap22633.T060R06

namespace Collatz.RiseCapsR3.Cap22633.T061
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 581 to 593 step 5 as rPart3_s1

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 593 to 605 step 5 as rPart3_s2

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 605 to 617 step 5 as rPart3_s3

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 617 to 629 step 5 as rPart3_s4

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 629 to 641 step 5 as rPart3_s5

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 641 to 653 step 5 as rPart3_s6

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 653 to 665 step 5 as rPart3_s7

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 665 to 677 step 5 as rPart3_s8

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 677 to 689 step 5 as rPart3_s9

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 689 to 701 step 5 as rPart3_s10

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 701 to 713 step 5 as rPart3_s11

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 713 to 725 step 5 as rPart3_s12

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 725 to 737 step 5 as rPart3_s13

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 737 to 749 step 5 as rPart3_s14

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 749 to 761 step 5 as rPart3_s15

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 761 to 773 step 5 as rPart3_s16

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 773 to 785 step 5 as rPart3_s17

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 785 to 797 step 5 as rPart3_s18

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 797 to 809 step 5 as rPart3_s19

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 809 to 821 step 5 as rPart3_s20

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 821 to 833 step 5 as rPart3_s21

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 833 to 835 step 5 as rPart3_s22

theorem rPart3 : CertSideR3 pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 581 835 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)) (CertSideR3.join rPart3_s21 rPart3_s22)))

end Collatz.RiseCapsR3.Cap22633.T061
