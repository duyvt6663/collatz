import Collatz.RiseCapsR3.Cap3499.T014Tab
import Collatz.RiseCapsR3.Cap3499.T012R01

namespace Collatz.RiseCapsR3.Cap3499.T014
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 0 to 174 step 43 as rPart1_s1

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 174 to 247 step 30 as rPart1_s2

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 247 to 303 step 25 as rPart1_s3

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 303 to 350 step 21 as rPart1_s4

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 350 to 391 step 19 as rPart1_s5

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 391 to 428 step 17 as rPart1_s6

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 428 to 463 step 16 as rPart1_s7

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 463 to 495 step 15 as rPart1_s8

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 495 to 525 step 14 as rPart1_s9

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 525 to 554 step 13 as rPart1_s10

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 554 to 581 step 13 as rPart1_s11

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 581 to 607 step 12 as rPart1_s12

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 607 to 632 step 11 as rPart1_s13

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 632 to 656 step 11 as rPart1_s14

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 656 to 679 step 11 as rPart1_s15

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 679 to 701 step 10 as rPart1_s16

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 701 to 723 step 10 as rPart1_s17

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 723 to 724 step 10 as rPart1_s18

theorem rPart1 : CertSideR3 pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 0 724 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) (CertSideR3.join rPart1_s17 rPart1_s18))

end Collatz.RiseCapsR3.Cap3499.T014
