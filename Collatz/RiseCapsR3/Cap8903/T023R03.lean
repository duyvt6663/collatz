import Collatz.RiseCapsR3.Cap8903.T023Tab
import Collatz.RiseCapsR3.Cap8903.T022R03

namespace Collatz.RiseCapsR3.Cap8903.T023
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 2688 160 895 false 1790 1048 34 19 6234 7 from 714 to 747 step 16 as rPart3_s1

r3SideRPart pt 8903 8929 2688 160 895 false 1790 1048 34 19 6234 7 from 747 to 780 step 16 as rPart3_s2

r3SideRPart pt 8903 8929 2688 160 895 false 1790 1048 34 19 6234 7 from 780 to 813 step 16 as rPart3_s3

r3SideRPart pt 8903 8929 2688 160 895 false 1790 1048 34 19 6234 7 from 813 to 846 step 16 as rPart3_s4

r3SideRPart pt 8903 8929 2688 160 895 false 1790 1048 34 19 6234 7 from 846 to 879 step 16 as rPart3_s5

r3SideRPart pt 8903 8929 2688 160 895 false 1790 1048 34 19 6234 7 from 879 to 888 step 16 as rPart3_s6

theorem rPart3 : CertSideR3 pt 8903 8929 2688 160 895 false 1790 1048 34 19 6234 7 714 888 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join rPart3_s5 rPart3_s6))

end Collatz.RiseCapsR3.Cap8903.T023
