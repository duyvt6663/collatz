import Collatz.RiseCapsR3.Cap14197.T030Tab

namespace Collatz.RiseCapsR3.Cap14197.T030
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 684 to 702 step 8 as rPart4_s1

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 702 to 720 step 8 as rPart4_s2

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 720 to 738 step 8 as rPart4_s3

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 738 to 756 step 8 as rPart4_s4

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 756 to 774 step 8 as rPart4_s5

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 774 to 792 step 8 as rPart4_s6

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 792 to 810 step 8 as rPart4_s7

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 810 to 828 step 8 as rPart4_s8

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 828 to 846 step 8 as rPart4_s9

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 846 to 864 step 8 as rPart4_s10

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 864 to 882 step 8 as rPart4_s11

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 882 to 895 step 8 as rPart4_s12

theorem rPart4 : CertSideR3 pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 684 895 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)))

end Collatz.RiseCapsR3.Cap14197.T030
