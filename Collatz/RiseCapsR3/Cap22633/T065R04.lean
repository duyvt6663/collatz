import Collatz.RiseCapsR3.Cap22633.T065Tab
import Collatz.RiseCapsR3.Cap22633.T063R06

namespace Collatz.RiseCapsR3.Cap22633.T065
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 616 to 621 step 2 as rPart4_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 621 to 626 step 2 as rPart4_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 626 to 631 step 2 as rPart4_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 631 to 635 step 1 as rPart4_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 635 to 639 step 1 as rPart4_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 639 to 643 step 1 as rPart4_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 643 to 647 step 1 as rPart4_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 647 to 651 step 1 as rPart4_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 651 to 655 step 1 as rPart4_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 655 to 659 step 1 as rPart4_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 659 to 663 step 1 as rPart4_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 663 to 667 step 1 as rPart4_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 667 to 671 step 1 as rPart4_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 671 to 675 step 1 as rPart4_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 675 to 679 step 1 as rPart4_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 679 to 683 step 1 as rPart4_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 683 to 687 step 1 as rPart4_s17

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 687 to 691 step 1 as rPart4_s18

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 691 to 695 step 1 as rPart4_s19

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 695 to 699 step 1 as rPart4_s20

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 699 to 703 step 1 as rPart4_s21

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 703 to 707 step 1 as rPart4_s22

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 707 to 711 step 1 as rPart4_s23

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 711 to 712 step 1 as rPart4_s24

theorem rPart4 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 616 712 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) (CertSideR3.join rPart4_s19 rPart4_s20)) (CertSideR3.join (CertSideR3.join rPart4_s21 rPart4_s22) (CertSideR3.join rPart4_s23 rPart4_s24))))

end Collatz.RiseCapsR3.Cap22633.T065
