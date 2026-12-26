import Collatz.RiseCapsR3.Cap8903.T022Tab
import Collatz.RiseCapsR3.Cap8903.T021R02

namespace Collatz.RiseCapsR3.Cap8903.T022
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 545 to 578 step 16 as rPart2_s1

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 578 to 611 step 16 as rPart2_s2

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 611 to 644 step 16 as rPart2_s3

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 644 to 677 step 16 as rPart2_s4

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 677 to 710 step 16 as rPart2_s5

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 710 to 743 step 16 as rPart2_s6

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 743 to 776 step 16 as rPart2_s7

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 776 to 809 step 16 as rPart2_s8

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 809 to 842 step 16 as rPart2_s9

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 842 to 875 step 16 as rPart2_s10

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 875 to 908 step 16 as rPart2_s11

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 908 to 941 step 16 as rPart2_s12

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 941 to 974 step 16 as rPart2_s13

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 974 to 1007 step 16 as rPart2_s14

r3SideRPart pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 from 1007 to 1031 step 16 as rPart2_s15

theorem rPart2 : CertSideR3 pt 8903 8929 896 160 895 false 658 385 34 23 8026 4 545 1031 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) rPart2_s15)))

end Collatz.RiseCapsR3.Cap8903.T022
