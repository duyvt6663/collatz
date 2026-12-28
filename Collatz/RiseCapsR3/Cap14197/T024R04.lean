import Collatz.RiseCapsR3.Cap14197.T024Tab

namespace Collatz.RiseCapsR3.Cap14197.T024
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 663 to 681 step 8 as rPart4_s1

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 681 to 699 step 8 as rPart4_s2

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 699 to 717 step 8 as rPart4_s3

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 717 to 735 step 8 as rPart4_s4

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 735 to 753 step 8 as rPart4_s5

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 753 to 771 step 8 as rPart4_s6

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 771 to 789 step 8 as rPart4_s7

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 789 to 807 step 8 as rPart4_s8

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 807 to 825 step 8 as rPart4_s9

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 825 to 843 step 8 as rPart4_s10

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 843 to 861 step 8 as rPart4_s11

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 861 to 864 step 8 as rPart4_s12

theorem rPart4 : CertSideR3 pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 663 864 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)))

end Collatz.RiseCapsR3.Cap14197.T024
