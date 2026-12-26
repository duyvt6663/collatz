import Collatz.RiseCapsR3.Cap14197.T031Tab
import Collatz.RiseCapsR3.Cap14197.T031R04

namespace Collatz.RiseCapsR3.Cap14197.T031
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 593 to 597 step 1 as rPart5_s1

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 597 to 601 step 1 as rPart5_s2

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 601 to 605 step 1 as rPart5_s3

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 605 to 609 step 1 as rPart5_s4

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 609 to 613 step 1 as rPart5_s5

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 613 to 617 step 1 as rPart5_s6

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 617 to 621 step 1 as rPart5_s7

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 621 to 625 step 1 as rPart5_s8

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 625 to 629 step 1 as rPart5_s9

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 629 to 633 step 1 as rPart5_s10

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 633 to 636 step 1 as rPart5_s11

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 636 to 640 step 1 as rPart5_s12

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 640 to 644 step 1 as rPart5_s13

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 644 to 648 step 1 as rPart5_s14

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 648 to 652 step 1 as rPart5_s15

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 652 to 656 step 1 as rPart5_s16

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 656 to 660 step 1 as rPart5_s17

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 660 to 664 step 1 as rPart5_s18

theorem rPart5 : CertSideR3 pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 593 664 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s1 rPart5_s2) (CertSideR3.join rPart5_s3 rPart5_s4)) (CertSideR3.join (CertSideR3.join rPart5_s5 rPart5_s6) (CertSideR3.join rPart5_s7 rPart5_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s9 rPart5_s10) (CertSideR3.join rPart5_s11 rPart5_s12)) (CertSideR3.join (CertSideR3.join rPart5_s13 rPart5_s14) (CertSideR3.join rPart5_s15 rPart5_s16)))) (CertSideR3.join rPart5_s17 rPart5_s18))

end Collatz.RiseCapsR3.Cap14197.T031
