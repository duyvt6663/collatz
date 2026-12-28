import Collatz.RiseCapsR3.Cap8903.T022Tab

namespace Collatz.RiseCapsR3.Cap8903.T022
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1517 to 1550 step 16 as rPart4_s1

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1550 to 1583 step 16 as rPart4_s2

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1583 to 1616 step 16 as rPart4_s3

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1616 to 1649 step 16 as rPart4_s4

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1649 to 1682 step 16 as rPart4_s5

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1682 to 1715 step 16 as rPart4_s6

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1715 to 1748 step 16 as rPart4_s7

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1748 to 1781 step 16 as rPart4_s8

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1781 to 1814 step 16 as rPart4_s9

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1814 to 1847 step 16 as rPart4_s10

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1847 to 1880 step 16 as rPart4_s11

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1880 to 1913 step 16 as rPart4_s12

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1913 to 1946 step 16 as rPart4_s13

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1946 to 1979 step 16 as rPart4_s14

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1979 to 2001 step 16 as rPart4_s15

theorem rPart4 : CertSideR3 pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 1517 2001 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) rPart4_s15)))

end Collatz.RiseCapsR3.Cap8903.T022
