import Collatz.RiseCapsR3.Cap14197.T004Tab
import Collatz.RiseCapsR3.Cap14197.T004R01

namespace Collatz.RiseCapsR3.Cap14197.T004
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 11925 to 12306 step 128 as rPart4_s1

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 12306 to 12687 step 128 as rPart4_s2

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 12687 to 13068 step 128 as rPart4_s3

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 13068 to 13449 step 128 as rPart4_s4

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 13449 to 13830 step 128 as rPart4_s5

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 13830 to 14188 step 128 as rPart4_s6

theorem rPart4 : CertSideR3 pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 11925 14188 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join rPart4_s5 rPart4_s6))

end Collatz.RiseCapsR3.Cap14197.T004
