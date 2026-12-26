import Collatz.RiseCapsR3.Cap14197.T033Tab
import Collatz.RiseCapsR3.Cap14197.T033R02

namespace Collatz.RiseCapsR3.Cap14197.T033
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 621 to 624 step 1 as rPart6_s1

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 624 to 627 step 1 as rPart6_s2

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 627 to 630 step 1 as rPart6_s3

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 630 to 633 step 1 as rPart6_s4

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 633 to 636 step 1 as rPart6_s5

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 636 to 640 step 1 as rPart6_s6

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 640 to 644 step 1 as rPart6_s7

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 644 to 648 step 1 as rPart6_s8

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 648 to 652 step 1 as rPart6_s9

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 652 to 656 step 1 as rPart6_s10

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 656 to 660 step 1 as rPart6_s11

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 660 to 664 step 1 as rPart6_s12

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 664 to 668 step 1 as rPart6_s13

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 668 to 672 step 1 as rPart6_s14

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 672 to 676 step 1 as rPart6_s15

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 676 to 680 step 1 as rPart6_s16

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 680 to 684 step 1 as rPart6_s17

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 684 to 688 step 1 as rPart6_s18

theorem rPart6 : CertSideR3 pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 621 688 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s1 rPart6_s2) (CertSideR3.join rPart6_s3 rPart6_s4)) (CertSideR3.join (CertSideR3.join rPart6_s5 rPart6_s6) (CertSideR3.join rPart6_s7 rPart6_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s9 rPart6_s10) (CertSideR3.join rPart6_s11 rPart6_s12)) (CertSideR3.join (CertSideR3.join rPart6_s13 rPart6_s14) (CertSideR3.join rPart6_s15 rPart6_s16)))) (CertSideR3.join rPart6_s17 rPart6_s18))

end Collatz.RiseCapsR3.Cap14197.T033
