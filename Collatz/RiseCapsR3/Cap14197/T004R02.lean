import Collatz.RiseCapsR3.Cap14197.T004Tab
import Collatz.RiseCapsR3.Cap14197.Cutoffs03

namespace Collatz.RiseCapsR3.Cap14197.T004
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 3987 to 4368 step 128 as rPart2_s1

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 4368 to 4749 step 128 as rPart2_s2

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 4749 to 5130 step 128 as rPart2_s3

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 5130 to 5511 step 128 as rPart2_s4

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 5511 to 5892 step 128 as rPart2_s5

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 5892 to 6273 step 128 as rPart2_s6

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 6273 to 6654 step 128 as rPart2_s7

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 6654 to 7035 step 128 as rPart2_s8

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 7035 to 7416 step 128 as rPart2_s9

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 7416 to 7797 step 128 as rPart2_s10

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 7797 to 7956 step 128 as rPart2_s11

theorem rPart2 : CertSideR3 pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 3987 7956 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap14197.T004
