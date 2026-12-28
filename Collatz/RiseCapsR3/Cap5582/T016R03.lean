import Collatz.RiseCapsR3.Cap5582.T016Tab
import Collatz.RiseCapsR3.Cap5582.T016R01

namespace Collatz.RiseCapsR3.Cap5582.T016
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 727 to 760 step 16 as rPart3_s1

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 760 to 793 step 16 as rPart3_s2

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 793 to 826 step 16 as rPart3_s3

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 826 to 859 step 16 as rPart3_s4

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 859 to 892 step 16 as rPart3_s5

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 892 to 925 step 16 as rPart3_s6

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 925 to 958 step 16 as rPart3_s7

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 958 to 998 step 17 as rPart3_s8

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 998 to 1077 step 24 as rPart3_s9

r3SideRPart pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 from 1077 to 1116 step 114 as rPart3_s10

theorem rPart3 : CertSideR3 pt 5582 5604 1 160 895 false 93 55 34 21 5600 5 727 1116 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join rPart3_s9 rPart3_s10))

end Collatz.RiseCapsR3.Cap5582.T016
