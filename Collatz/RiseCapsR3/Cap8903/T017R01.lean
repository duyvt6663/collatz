import Collatz.RiseCapsR3.Cap8903.T017Tab

namespace Collatz.RiseCapsR3.Cap8903.T017
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 0 to 199 step 88 as rPart1_s1

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 199 to 376 step 88 as rPart1_s2

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 376 to 553 step 88 as rPart1_s3

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 553 to 730 step 88 as rPart1_s4

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 730 to 907 step 88 as rPart1_s5

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 907 to 1084 step 88 as rPart1_s6

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 1084 to 1261 step 88 as rPart1_s7

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 1261 to 1438 step 88 as rPart1_s8

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 1438 to 1615 step 88 as rPart1_s9

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 1615 to 1792 step 88 as rPart1_s10

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 1792 to 1860 step 88 as rPart1_s11

theorem rPart1 : CertSideR3 pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 0 1860 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap8903.T017
