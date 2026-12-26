import Collatz.RiseCapsR3.Cap14197.T031Tab
import Collatz.RiseCapsR3.Cap14197.T031R03

namespace Collatz.RiseCapsR3.Cap14197.T031
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 664 to 668 step 1 as rPart6_s1

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 668 to 672 step 1 as rPart6_s2

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 672 to 676 step 1 as rPart6_s3

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 676 to 680 step 1 as rPart6_s4

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 680 to 684 step 1 as rPart6_s5

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 684 to 688 step 1 as rPart6_s6

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 688 to 692 step 1 as rPart6_s7

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 692 to 696 step 1 as rPart6_s8

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 696 to 700 step 1 as rPart6_s9

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 700 to 704 step 1 as rPart6_s10

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 704 to 708 step 1 as rPart6_s11

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 708 to 712 step 1 as rPart6_s12

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 712 to 716 step 1 as rPart6_s13

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 716 to 720 step 1 as rPart6_s14

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 720 to 724 step 1 as rPart6_s15

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 724 to 728 step 1 as rPart6_s16

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 728 to 732 step 1 as rPart6_s17

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 732 to 736 step 1 as rPart6_s18

theorem rPart6 : CertSideR3 pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 664 736 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s1 rPart6_s2) (CertSideR3.join rPart6_s3 rPart6_s4)) (CertSideR3.join (CertSideR3.join rPart6_s5 rPart6_s6) (CertSideR3.join rPart6_s7 rPart6_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s9 rPart6_s10) (CertSideR3.join rPart6_s11 rPart6_s12)) (CertSideR3.join (CertSideR3.join rPart6_s13 rPart6_s14) (CertSideR3.join rPart6_s15 rPart6_s16)))) (CertSideR3.join rPart6_s17 rPart6_s18))

end Collatz.RiseCapsR3.Cap14197.T031
