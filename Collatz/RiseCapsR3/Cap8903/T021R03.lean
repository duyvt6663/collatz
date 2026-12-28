import Collatz.RiseCapsR3.Cap8903.T021Tab
import Collatz.RiseCapsR3.Cap8903.T020R03

namespace Collatz.RiseCapsR3.Cap8903.T021
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 724 to 757 step 16 as rPart3_s1

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 757 to 790 step 16 as rPart3_s2

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 790 to 823 step 16 as rPart3_s3

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 823 to 856 step 16 as rPart3_s4

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 856 to 889 step 16 as rPart3_s5

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 889 to 922 step 16 as rPart3_s6

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 922 to 955 step 16 as rPart3_s7

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 955 to 988 step 16 as rPart3_s8

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 988 to 1021 step 16 as rPart3_s9

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 1021 to 1054 step 16 as rPart3_s10

r3SideRPart pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 from 1054 to 1066 step 16 as rPart3_s11

theorem rPart3 : CertSideR3 pt 8903 8929 384 160 895 false 334 196 34 25 8538 6 724 1066 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) rPart3_s11))

end Collatz.RiseCapsR3.Cap8903.T021
