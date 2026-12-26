import Collatz.RiseCapsR3.Cap22633.T046Tab
import Collatz.RiseCapsR3.Cap22633.T045R03

namespace Collatz.RiseCapsR3.Cap22633.T046
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 521 to 539 step 8 as rPart2_s1

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 539 to 557 step 8 as rPart2_s2

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 557 to 575 step 8 as rPart2_s3

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 575 to 593 step 8 as rPart2_s4

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 593 to 611 step 8 as rPart2_s5

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 611 to 629 step 8 as rPart2_s6

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 629 to 647 step 8 as rPart2_s7

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 647 to 665 step 8 as rPart2_s8

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 665 to 683 step 8 as rPart2_s9

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 683 to 701 step 8 as rPart2_s10

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 701 to 719 step 8 as rPart2_s11

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 719 to 737 step 8 as rPart2_s12

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 737 to 755 step 8 as rPart2_s13

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 755 to 773 step 8 as rPart2_s14

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 773 to 791 step 8 as rPart2_s15

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 791 to 809 step 8 as rPart2_s16

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 809 to 827 step 8 as rPart2_s17

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 827 to 845 step 8 as rPart2_s18

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 845 to 863 step 8 as rPart2_s19

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 863 to 881 step 8 as rPart2_s20

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 881 to 899 step 8 as rPart2_s21

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 899 to 917 step 8 as rPart2_s22

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 917 to 935 step 8 as rPart2_s23

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 935 to 953 step 8 as rPart2_s24

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 953 to 967 step 8 as rPart2_s25

theorem rPart2 : CertSideR3 pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 521 967 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) (CertSideR3.join rPart2_s19 rPart2_s20)) (CertSideR3.join (CertSideR3.join rPart2_s21 rPart2_s22) (CertSideR3.join rPart2_s23 rPart2_s24))) rPart2_s25))

end Collatz.RiseCapsR3.Cap22633.T046
