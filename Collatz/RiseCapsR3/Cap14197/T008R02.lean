import Collatz.RiseCapsR3.Cap14197.T008Tab
import Collatz.RiseCapsR3.Cap14197.T006R04

namespace Collatz.RiseCapsR3.Cap14197.T008
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 3989 to 4370 step 128 as rPart2_s1

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 4370 to 4751 step 128 as rPart2_s2

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 4751 to 5132 step 128 as rPart2_s3

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 5132 to 5513 step 128 as rPart2_s4

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 5513 to 5894 step 128 as rPart2_s5

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 5894 to 6275 step 128 as rPart2_s6

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 6275 to 6656 step 128 as rPart2_s7

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 6656 to 7037 step 128 as rPart2_s8

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 7037 to 7418 step 128 as rPart2_s9

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 7418 to 7799 step 128 as rPart2_s10

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 7799 to 7958 step 128 as rPart2_s11

theorem rPart2 : CertSideR3 pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 3989 7958 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap14197.T008
