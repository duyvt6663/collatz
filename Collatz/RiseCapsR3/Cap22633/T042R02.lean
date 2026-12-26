import Collatz.RiseCapsR3.Cap22633.T042Tab
import Collatz.RiseCapsR3.Cap22633.T041R02

namespace Collatz.RiseCapsR3.Cap22633.T042
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 558 to 576 step 8 as rPart2_s1

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 576 to 594 step 8 as rPart2_s2

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 594 to 612 step 8 as rPart2_s3

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 612 to 630 step 8 as rPart2_s4

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 630 to 648 step 8 as rPart2_s5

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 648 to 666 step 8 as rPart2_s6

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 666 to 684 step 8 as rPart2_s7

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 684 to 702 step 8 as rPart2_s8

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 702 to 720 step 8 as rPart2_s9

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 720 to 738 step 8 as rPart2_s10

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 738 to 756 step 8 as rPart2_s11

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 756 to 774 step 8 as rPart2_s12

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 774 to 792 step 8 as rPart2_s13

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 792 to 810 step 8 as rPart2_s14

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 810 to 828 step 8 as rPart2_s15

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 828 to 846 step 8 as rPart2_s16

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 846 to 864 step 8 as rPart2_s17

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 864 to 882 step 8 as rPart2_s18

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 882 to 900 step 8 as rPart2_s19

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 900 to 918 step 8 as rPart2_s20

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 918 to 936 step 8 as rPart2_s21

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 936 to 954 step 8 as rPart2_s22

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 954 to 972 step 8 as rPart2_s23

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 972 to 990 step 8 as rPart2_s24

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 990 to 1004 step 8 as rPart2_s25

theorem rPart2 : CertSideR3 pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 558 1004 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) (CertSideR3.join rPart2_s19 rPart2_s20)) (CertSideR3.join (CertSideR3.join rPart2_s21 rPart2_s22) (CertSideR3.join rPart2_s23 rPart2_s24))) rPart2_s25))

end Collatz.RiseCapsR3.Cap22633.T042
