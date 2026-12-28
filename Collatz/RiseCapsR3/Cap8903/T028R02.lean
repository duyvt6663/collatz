import Collatz.RiseCapsR3.Cap8903.T028Tab
import Collatz.RiseCapsR3.Cap8903.T027R04

namespace Collatz.RiseCapsR3.Cap8903.T028
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 135 to 143 step 3 as rPart2_s1

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 143 to 151 step 3 as rPart2_s2

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 151 to 159 step 3 as rPart2_s3

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 159 to 167 step 3 as rPart2_s4

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 167 to 175 step 3 as rPart2_s5

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 175 to 183 step 3 as rPart2_s6

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 183 to 191 step 3 as rPart2_s7

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 191 to 199 step 3 as rPart2_s8

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 199 to 207 step 3 as rPart2_s9

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 207 to 211 step 3 as rPart2_s10

theorem rPart2 : CertSideR3 pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 135 211 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join rPart2_s9 rPart2_s10))

end Collatz.RiseCapsR3.Cap8903.T028
