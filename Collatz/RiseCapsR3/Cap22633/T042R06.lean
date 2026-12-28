import Collatz.RiseCapsR3.Cap22633.T042Tab
import Collatz.RiseCapsR3.Cap22633.T042R02

namespace Collatz.RiseCapsR3.Cap22633.T042
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2342 to 2360 step 8 as rPart6_s1

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2360 to 2378 step 8 as rPart6_s2

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2378 to 2396 step 8 as rPart6_s3

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2396 to 2414 step 8 as rPart6_s4

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2414 to 2432 step 8 as rPart6_s5

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2432 to 2450 step 8 as rPart6_s6

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2450 to 2468 step 8 as rPart6_s7

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2468 to 2486 step 8 as rPart6_s8

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2486 to 2504 step 8 as rPart6_s9

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2504 to 2522 step 8 as rPart6_s10

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2522 to 2540 step 8 as rPart6_s11

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2540 to 2558 step 8 as rPart6_s12

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2558 to 2576 step 8 as rPart6_s13

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2576 to 2594 step 8 as rPart6_s14

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2594 to 2612 step 8 as rPart6_s15

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2612 to 2630 step 8 as rPart6_s16

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2630 to 2648 step 8 as rPart6_s17

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2648 to 2666 step 8 as rPart6_s18

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2666 to 2684 step 8 as rPart6_s19

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2684 to 2702 step 8 as rPart6_s20

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2702 to 2720 step 8 as rPart6_s21

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2720 to 2738 step 8 as rPart6_s22

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2738 to 2756 step 8 as rPart6_s23

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2756 to 2774 step 8 as rPart6_s24

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2774 to 2784 step 8 as rPart6_s25

theorem rPart6 : CertSideR3 pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 2342 2784 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s1 rPart6_s2) (CertSideR3.join rPart6_s3 rPart6_s4)) (CertSideR3.join (CertSideR3.join rPart6_s5 rPart6_s6) (CertSideR3.join rPart6_s7 rPart6_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s9 rPart6_s10) (CertSideR3.join rPart6_s11 rPart6_s12)) (CertSideR3.join (CertSideR3.join rPart6_s13 rPart6_s14) (CertSideR3.join rPart6_s15 rPart6_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s17 rPart6_s18) (CertSideR3.join rPart6_s19 rPart6_s20)) (CertSideR3.join (CertSideR3.join rPart6_s21 rPart6_s22) (CertSideR3.join rPart6_s23 rPart6_s24))) rPart6_s25))

end Collatz.RiseCapsR3.Cap22633.T042
