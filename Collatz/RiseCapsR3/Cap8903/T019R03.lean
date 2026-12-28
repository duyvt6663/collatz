import Collatz.RiseCapsR3.Cap8903.T019Tab

namespace Collatz.RiseCapsR3.Cap8903.T019
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 725 to 758 step 16 as rPart3_s1

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 758 to 791 step 16 as rPart3_s2

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 791 to 824 step 16 as rPart3_s3

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 824 to 857 step 16 as rPart3_s4

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 857 to 890 step 16 as rPart3_s5

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 890 to 923 step 16 as rPart3_s6

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 923 to 956 step 16 as rPart3_s7

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 956 to 989 step 16 as rPart3_s8

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 989 to 1022 step 16 as rPart3_s9

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 1022 to 1055 step 16 as rPart3_s10

r3SideRPart pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 from 1055 to 1068 step 16 as rPart3_s11

theorem rPart3 : CertSideR3 pt 8903 8929 1 160 895 false 94 55 34 19 8921 6 725 1068 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) rPart3_s11))

end Collatz.RiseCapsR3.Cap8903.T019
