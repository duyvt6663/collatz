import Collatz.RiseCapsR3.Cap14197.T008Tab
import Collatz.RiseCapsR3.Cap14197.T006R03

namespace Collatz.RiseCapsR3.Cap14197.T008
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 11927 to 12308 step 128 as rPart4_s1

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 12308 to 12689 step 128 as rPart4_s2

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 12689 to 13070 step 128 as rPart4_s3

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 13070 to 13451 step 128 as rPart4_s4

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 13451 to 13832 step 128 as rPart4_s5

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 13832 to 14131 step 128 as rPart4_s6

theorem rPart4 : CertSideR3 pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 11927 14131 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join rPart4_s5 rPart4_s6))

end Collatz.RiseCapsR3.Cap14197.T008
