import Collatz.RiseCapsR3.Cap8903.T028Tab

namespace Collatz.RiseCapsR3.Cap8903.T028
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 0 to 42 step 10 as rPart1_s1

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 42 to 59 step 7 as rPart1_s2

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 59 to 72 step 5 as rPart1_s3

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 72 to 83 step 5 as rPart1_s4

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 83 to 93 step 4 as rPart1_s5

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 93 to 102 step 4 as rPart1_s6

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 102 to 110 step 3 as rPart1_s7

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 110 to 118 step 3 as rPart1_s8

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 118 to 126 step 3 as rPart1_s9

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 126 to 134 step 3 as rPart1_s10

r3SideRPart pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 from 134 to 135 step 3 as rPart1_s11

theorem rPart1 : CertSideR3 pt 8903 8929 3840 896 896 true 2338 1368 34 667 5082 18 0 135 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap8903.T028
