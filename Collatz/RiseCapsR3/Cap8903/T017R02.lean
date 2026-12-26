import Collatz.RiseCapsR3.Cap8903.T017Tab
import Collatz.RiseCapsR3.Cap8903.Batch006

namespace Collatz.RiseCapsR3.Cap8903.T017
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 1860 to 2037 step 88 as rPart2_s1

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 2037 to 2214 step 88 as rPart2_s2

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 2214 to 2391 step 88 as rPart2_s3

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 2391 to 2568 step 88 as rPart2_s4

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 2568 to 2745 step 88 as rPart2_s5

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 2745 to 2922 step 88 as rPart2_s6

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 2922 to 3099 step 88 as rPart2_s7

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 3099 to 3276 step 88 as rPart2_s8

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 3276 to 3453 step 88 as rPart2_s9

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 3453 to 3630 step 88 as rPart2_s10

r3SideRPart pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 from 3630 to 3699 step 88 as rPart2_s11

theorem rPart2 : CertSideR3 pt 8903 8929 896 24 159 false 576 337 34 21 8026 2 1860 3699 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap8903.T017
