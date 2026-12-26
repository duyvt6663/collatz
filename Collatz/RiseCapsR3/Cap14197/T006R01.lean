import Collatz.RiseCapsR3.Cap14197.T006Tab
import Collatz.RiseCapsR3.Cap14197.T004R03

namespace Collatz.RiseCapsR3.Cap14197.T006
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 0 to 400 step 128 as rPart1_s1

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 400 to 781 step 128 as rPart1_s2

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 781 to 1162 step 128 as rPart1_s3

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 1162 to 1543 step 128 as rPart1_s4

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 1543 to 1924 step 128 as rPart1_s5

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 1924 to 2305 step 128 as rPart1_s6

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 2305 to 2686 step 128 as rPart1_s7

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 2686 to 3067 step 128 as rPart1_s8

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 3067 to 3448 step 128 as rPart1_s9

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 3448 to 3829 step 128 as rPart1_s10

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 3829 to 3988 step 128 as rPart1_s11

theorem rPart1 : CertSideR3 pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 0 3988 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap14197.T006
