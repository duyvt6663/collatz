import Collatz.RiseCapsR3.Cap5582.T016Tab
import Collatz.RiseCapsR3.Cap5582.Batch004

namespace Collatz.RiseCapsR3.Cap5582.T016
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 387 to 420 step 16 as rPart2_s1

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 420 to 453 step 16 as rPart2_s2

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 453 to 486 step 16 as rPart2_s3

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 486 to 519 step 16 as rPart2_s4

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 519 to 552 step 16 as rPart2_s5

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 552 to 585 step 16 as rPart2_s6

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 585 to 618 step 16 as rPart2_s7

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 618 to 651 step 16 as rPart2_s8

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 651 to 684 step 16 as rPart2_s9

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 684 to 717 step 16 as rPart2_s10

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 717 to 727 step 16 as rPart2_s11

theorem rPart2 : CertSideR3 pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 387 727 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap5582.T016
