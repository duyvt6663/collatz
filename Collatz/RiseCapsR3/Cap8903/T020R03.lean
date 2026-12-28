import Collatz.RiseCapsR3.Cap8903.T020Tab
import Collatz.RiseCapsR3.Cap8903.T019R03

namespace Collatz.RiseCapsR3.Cap8903.T020
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 726 to 759 step 16 as rPart3_s1

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 759 to 792 step 16 as rPart3_s2

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 792 to 825 step 16 as rPart3_s3

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 825 to 858 step 16 as rPart3_s4

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 858 to 891 step 16 as rPart3_s5

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 891 to 924 step 16 as rPart3_s6

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 924 to 957 step 16 as rPart3_s7

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 957 to 990 step 16 as rPart3_s8

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 990 to 1023 step 16 as rPart3_s9

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 1023 to 1056 step 16 as rPart3_s10

r3SideRPart pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 from 1056 to 1069 step 16 as rPart3_s11

theorem rPart3 : CertSideR3 pt 8903 8929 160 160 895 false 196 115 34 19 8762 6 726 1069 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) rPart3_s11))

end Collatz.RiseCapsR3.Cap8903.T020
