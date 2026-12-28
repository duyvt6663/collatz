import Collatz.RiseCapsR3.Cap14197.T006Tab
import Collatz.RiseCapsR3.Cap14197.Batch001

namespace Collatz.RiseCapsR3.Cap14197.T006
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 11926 to 12307 step 128 as rPart4_s1

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 12307 to 12688 step 128 as rPart4_s2

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 12688 to 13069 step 128 as rPart4_s3

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 13069 to 13450 step 128 as rPart4_s4

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 13450 to 13831 step 128 as rPart4_s5

r3SideRPart pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 from 13831 to 14172 step 128 as rPart4_s6

theorem rPart4 : CertSideR3 pt 14197 14227 24 1 63 false 15 9 32 21 14192 1 11926 14172 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join rPart4_s5 rPart4_s6))

end Collatz.RiseCapsR3.Cap14197.T006
