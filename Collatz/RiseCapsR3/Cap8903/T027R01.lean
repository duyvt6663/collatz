import Collatz.RiseCapsR3.Cap8903.T027Tab
import Collatz.RiseCapsR3.Cap8903.T026R01

namespace Collatz.RiseCapsR3.Cap8903.T027
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 0 to 60 step 14 as rPart1_s1

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 60 to 84 step 10 as rPart1_s2

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 84 to 103 step 8 as rPart1_s3

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 103 to 119 step 7 as rPart1_s4

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 119 to 133 step 6 as rPart1_s5

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 133 to 146 step 5 as rPart1_s6

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 146 to 158 step 5 as rPart1_s7

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 158 to 169 step 5 as rPart1_s8

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 169 to 179 step 4 as rPart1_s9

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 179 to 189 step 4 as rPart1_s10

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 189 to 198 step 4 as rPart1_s11

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 198 to 207 step 4 as rPart1_s12

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 207 to 216 step 3 as rPart1_s13

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 216 to 224 step 3 as rPart1_s14

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 224 to 232 step 3 as rPart1_s15

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 232 to 240 step 3 as rPart1_s16

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 240 to 244 step 3 as rPart1_s17

theorem rPart1 : CertSideR3 pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 0 244 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) rPart1_s17)

end Collatz.RiseCapsR3.Cap8903.T027
