import Collatz.RiseCapsR3.Cap22633.T050Tab

namespace Collatz.RiseCapsR3.Cap22633.T050
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 0 to 67 step 16 as rPart1_s1

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 67 to 95 step 11 as rPart1_s2

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 95 to 116 step 9 as rPart1_s3

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 116 to 134 step 8 as rPart1_s4

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 134 to 152 step 8 as rPart1_s5

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 152 to 170 step 8 as rPart1_s6

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 170 to 188 step 8 as rPart1_s7

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 188 to 206 step 8 as rPart1_s8

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 206 to 224 step 8 as rPart1_s9

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 224 to 242 step 8 as rPart1_s10

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 242 to 260 step 8 as rPart1_s11

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 260 to 278 step 8 as rPart1_s12

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 278 to 296 step 8 as rPart1_s13

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 296 to 314 step 8 as rPart1_s14

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 314 to 332 step 8 as rPart1_s15

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 332 to 350 step 8 as rPart1_s16

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 350 to 368 step 8 as rPart1_s17

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 368 to 386 step 8 as rPart1_s18

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 386 to 393 step 8 as rPart1_s19

theorem rPart1 : CertSideR3 pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 0 393 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) (CertSideR3.join (CertSideR3.join rPart1_s17 rPart1_s18) rPart1_s19))

end Collatz.RiseCapsR3.Cap22633.T050
