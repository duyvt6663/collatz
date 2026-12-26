import Collatz.RiseCapsR3.Cap14197.T025Tab

namespace Collatz.RiseCapsR3.Cap14197.T025
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 606 to 624 step 8 as rPart4_s1

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 624 to 642 step 8 as rPart4_s2

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 642 to 660 step 8 as rPart4_s3

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 660 to 678 step 8 as rPart4_s4

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 678 to 696 step 8 as rPart4_s5

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 696 to 714 step 8 as rPart4_s6

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 714 to 732 step 8 as rPart4_s7

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 732 to 752 step 9 as rPart4_s8

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 752 to 775 step 10 as rPart4_s9

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 775 to 804 step 12 as rPart4_s10

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 804 to 847 step 16 as rPart4_s11

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 847 to 863 step 31 as rPart4_s12

theorem rPart4 : CertSideR3 pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 606 863 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)))

end Collatz.RiseCapsR3.Cap14197.T025
