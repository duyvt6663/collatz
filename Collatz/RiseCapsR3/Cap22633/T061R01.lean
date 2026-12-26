import Collatz.RiseCapsR3.Cap22633.T061Tab

namespace Collatz.RiseCapsR3.Cap22633.T061
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 0 to 60 step 14 as rPart1_s1

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 60 to 84 step 10 as rPart1_s2

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 84 to 103 step 8 as rPart1_s3

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 103 to 119 step 7 as rPart1_s4

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 119 to 133 step 6 as rPart1_s5

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 133 to 146 step 5 as rPart1_s6

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 146 to 158 step 5 as rPart1_s7

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 158 to 170 step 5 as rPart1_s8

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 170 to 182 step 5 as rPart1_s9

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 182 to 194 step 5 as rPart1_s10

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 194 to 206 step 5 as rPart1_s11

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 206 to 218 step 5 as rPart1_s12

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 218 to 230 step 5 as rPart1_s13

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 230 to 242 step 5 as rPart1_s14

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 242 to 254 step 5 as rPart1_s15

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 254 to 266 step 5 as rPart1_s16

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 266 to 278 step 5 as rPart1_s17

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 278 to 290 step 5 as rPart1_s18

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 290 to 302 step 5 as rPart1_s19

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 302 to 314 step 5 as rPart1_s20

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 314 to 326 step 5 as rPart1_s21

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 326 to 327 step 5 as rPart1_s22

theorem rPart1 : CertSideR3 pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 0 327 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s17 rPart1_s18) (CertSideR3.join rPart1_s19 rPart1_s20)) (CertSideR3.join rPart1_s21 rPart1_s22)))

end Collatz.RiseCapsR3.Cap22633.T061
