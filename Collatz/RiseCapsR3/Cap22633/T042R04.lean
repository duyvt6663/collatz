import Collatz.RiseCapsR3.Cap22633.T042Tab

namespace Collatz.RiseCapsR3.Cap22633.T042
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1450 to 1468 step 8 as rPart4_s1

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1468 to 1486 step 8 as rPart4_s2

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1486 to 1504 step 8 as rPart4_s3

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1504 to 1522 step 8 as rPart4_s4

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1522 to 1540 step 8 as rPart4_s5

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1540 to 1558 step 8 as rPart4_s6

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1558 to 1576 step 8 as rPart4_s7

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1576 to 1594 step 8 as rPart4_s8

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1594 to 1612 step 8 as rPart4_s9

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1612 to 1630 step 8 as rPart4_s10

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1630 to 1648 step 8 as rPart4_s11

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1648 to 1666 step 8 as rPart4_s12

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1666 to 1684 step 8 as rPart4_s13

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1684 to 1702 step 8 as rPart4_s14

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1702 to 1720 step 8 as rPart4_s15

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1720 to 1738 step 8 as rPart4_s16

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1738 to 1756 step 8 as rPart4_s17

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1756 to 1774 step 8 as rPart4_s18

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1774 to 1792 step 8 as rPart4_s19

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1792 to 1810 step 8 as rPart4_s20

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1810 to 1828 step 8 as rPart4_s21

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1828 to 1846 step 8 as rPart4_s22

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1846 to 1864 step 8 as rPart4_s23

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1864 to 1882 step 8 as rPart4_s24

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1882 to 1896 step 8 as rPart4_s25

theorem rPart4 : CertSideR3 pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 1450 1896 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) (CertSideR3.join rPart4_s19 rPart4_s20)) (CertSideR3.join (CertSideR3.join rPart4_s21 rPart4_s22) (CertSideR3.join rPart4_s23 rPart4_s24))) rPart4_s25))

end Collatz.RiseCapsR3.Cap22633.T042
