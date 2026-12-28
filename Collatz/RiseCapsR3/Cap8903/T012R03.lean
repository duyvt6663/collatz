import Collatz.RiseCapsR3.Cap8903.T012Tab
import Collatz.RiseCapsR3.Cap8903.Batch004

namespace Collatz.RiseCapsR3.Cap8903.T012
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 3699 to 3876 step 88 as rPart3_s1

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 3876 to 4053 step 88 as rPart3_s2

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 4053 to 4230 step 88 as rPart3_s3

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 4230 to 4415 step 88 as rPart3_s4

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 4415 to 4451 step 128 as rPart3_s5

theorem rPart3 : CertSideR3 pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 3699 4451 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) rPart3_s5)

end Collatz.RiseCapsR3.Cap8903.T012
