import Collatz.RiseCapsR3.Cap8903.T022Tab
import Collatz.RiseCapsR3.Cap8903.T021R03

namespace Collatz.RiseCapsR3.Cap8903.T022
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1031 to 1064 step 16 as rPart3_s1

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1064 to 1097 step 16 as rPart3_s2

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1097 to 1130 step 16 as rPart3_s3

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1130 to 1163 step 16 as rPart3_s4

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1163 to 1196 step 16 as rPart3_s5

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1196 to 1229 step 16 as rPart3_s6

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1229 to 1262 step 16 as rPart3_s7

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1262 to 1295 step 16 as rPart3_s8

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1295 to 1328 step 16 as rPart3_s9

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1328 to 1361 step 16 as rPart3_s10

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1361 to 1394 step 16 as rPart3_s11

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1394 to 1427 step 16 as rPart3_s12

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1427 to 1460 step 16 as rPart3_s13

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1460 to 1493 step 16 as rPart3_s14

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1493 to 1517 step 16 as rPart3_s15

theorem rPart3 : CertSideR3 pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 1031 1517 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) rPart3_s15)))

end Collatz.RiseCapsR3.Cap8903.T022
