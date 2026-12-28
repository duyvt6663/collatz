import Collatz.RiseCapsR3.Cap22633.T060Tab

namespace Collatz.RiseCapsR3.Cap22633.T060
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 624 to 636 step 3 as rPart4_s1

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 636 to 648 step 3 as rPart4_s2

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 648 to 660 step 3 as rPart4_s3

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 660 to 672 step 3 as rPart4_s4

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 672 to 684 step 3 as rPart4_s5

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 684 to 696 step 3 as rPart4_s6

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 696 to 708 step 3 as rPart4_s7

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 708 to 720 step 3 as rPart4_s8

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 720 to 732 step 3 as rPart4_s9

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 732 to 744 step 3 as rPart4_s10

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 744 to 756 step 3 as rPart4_s11

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 756 to 768 step 3 as rPart4_s12

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 768 to 780 step 3 as rPart4_s13

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 780 to 792 step 3 as rPart4_s14

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 792 to 804 step 3 as rPart4_s15

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 804 to 816 step 3 as rPart4_s16

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 816 to 828 step 3 as rPart4_s17

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 828 to 832 step 3 as rPart4_s18

theorem rPart4 : CertSideR3 pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 624 832 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join rPart4_s17 rPart4_s18))

end Collatz.RiseCapsR3.Cap22633.T060
