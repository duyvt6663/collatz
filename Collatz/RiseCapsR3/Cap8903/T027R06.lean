import Collatz.RiseCapsR3.Cap8903.T027Tab
import Collatz.RiseCapsR3.Cap8903.T027R01

namespace Collatz.RiseCapsR3.Cap8903.T027
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 650 to 659 step 4 as rPart6_s1

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 659 to 668 step 4 as rPart6_s2

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 668 to 678 step 4 as rPart6_s3

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 678 to 688 step 4 as rPart6_s4

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 688 to 698 step 4 as rPart6_s5

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 698 to 709 step 5 as rPart6_s6

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 709 to 720 step 5 as rPart6_s7

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 720 to 732 step 5 as rPart6_s8

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 732 to 744 step 5 as rPart6_s9

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 744 to 757 step 6 as rPart6_s10

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 757 to 771 step 6 as rPart6_s11

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 771 to 786 step 7 as rPart6_s12

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 786 to 802 step 7 as rPart6_s13

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 802 to 820 step 8 as rPart6_s14

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 820 to 841 step 9 as rPart6_s15

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 841 to 866 step 11 as rPart6_s16

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 866 to 890 step 14 as rPart6_s17

theorem rPart6 : CertSideR3 pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 650 890 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s1 rPart6_s2) (CertSideR3.join rPart6_s3 rPart6_s4)) (CertSideR3.join (CertSideR3.join rPart6_s5 rPart6_s6) (CertSideR3.join rPart6_s7 rPart6_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s9 rPart6_s10) (CertSideR3.join rPart6_s11 rPart6_s12)) (CertSideR3.join (CertSideR3.join rPart6_s13 rPart6_s14) (CertSideR3.join rPart6_s15 rPart6_s16)))) rPart6_s17)

end Collatz.RiseCapsR3.Cap8903.T027
