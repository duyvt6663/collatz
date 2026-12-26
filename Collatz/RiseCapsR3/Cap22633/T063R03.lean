import Collatz.RiseCapsR3.Cap22633.T063Tab
import Collatz.RiseCapsR3.Cap22633.T062R03

namespace Collatz.RiseCapsR3.Cap22633.T063
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 552 to 564 step 5 as rPart3_s1

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 564 to 576 step 5 as rPart3_s2

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 576 to 588 step 5 as rPart3_s3

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 588 to 600 step 5 as rPart3_s4

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 600 to 612 step 5 as rPart3_s5

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 612 to 624 step 5 as rPart3_s6

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 624 to 636 step 5 as rPart3_s7

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 636 to 648 step 5 as rPart3_s8

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 648 to 660 step 5 as rPart3_s9

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 660 to 672 step 5 as rPart3_s10

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 672 to 684 step 5 as rPart3_s11

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 684 to 696 step 5 as rPart3_s12

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 696 to 708 step 5 as rPart3_s13

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 708 to 720 step 5 as rPart3_s14

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 720 to 732 step 5 as rPart3_s15

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 732 to 744 step 5 as rPart3_s16

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 744 to 756 step 5 as rPart3_s17

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 756 to 768 step 5 as rPart3_s18

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 768 to 780 step 5 as rPart3_s19

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 780 to 792 step 5 as rPart3_s20

theorem rPart3 : CertSideR3 pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 552 792 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)))

end Collatz.RiseCapsR3.Cap22633.T063
