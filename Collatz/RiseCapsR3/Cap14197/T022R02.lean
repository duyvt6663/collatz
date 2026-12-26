import Collatz.RiseCapsR3.Cap14197.T022Tab
import Collatz.RiseCapsR3.Cap14197.T021R02

namespace Collatz.RiseCapsR3.Cap14197.T022
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 412 to 430 step 8 as rPart2_s1

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 430 to 448 step 8 as rPart2_s2

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 448 to 466 step 8 as rPart2_s3

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 466 to 484 step 8 as rPart2_s4

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 484 to 502 step 8 as rPart2_s5

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 502 to 520 step 8 as rPart2_s6

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 520 to 538 step 8 as rPart2_s7

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 538 to 556 step 8 as rPart2_s8

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 556 to 574 step 8 as rPart2_s9

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 574 to 592 step 8 as rPart2_s10

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 592 to 610 step 8 as rPart2_s11

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 610 to 628 step 8 as rPart2_s12

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 628 to 646 step 8 as rPart2_s13

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 646 to 664 step 8 as rPart2_s14

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 664 to 682 step 8 as rPart2_s15

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 682 to 700 step 8 as rPart2_s16

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 700 to 718 step 8 as rPart2_s17

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 718 to 734 step 8 as rPart2_s18

theorem rPart2 : CertSideR3 pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 412 734 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join rPart2_s17 rPart2_s18))

end Collatz.RiseCapsR3.Cap14197.T022
