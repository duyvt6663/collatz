import Collatz.RiseCapsR3.Cap8903.T027Tab
import Collatz.RiseCapsR3.Cap8903.T026R02

namespace Collatz.RiseCapsR3.Cap8903.T027
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 244 to 251 step 3 as rPart2_s1

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 251 to 258 step 3 as rPart2_s2

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 258 to 265 step 3 as rPart2_s3

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 265 to 272 step 3 as rPart2_s4

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 272 to 279 step 3 as rPart2_s5

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 279 to 285 step 2 as rPart2_s6

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 285 to 291 step 2 as rPart2_s7

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 291 to 297 step 2 as rPart2_s8

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 297 to 303 step 2 as rPart2_s9

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 303 to 309 step 2 as rPart2_s10

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 309 to 315 step 2 as rPart2_s11

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 315 to 321 step 2 as rPart2_s12

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 321 to 327 step 2 as rPart2_s13

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 327 to 333 step 2 as rPart2_s14

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 333 to 339 step 2 as rPart2_s15

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 339 to 344 step 2 as rPart2_s16

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 344 to 345 step 2 as rPart2_s17

theorem rPart2 : CertSideR3 pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 244 345 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) rPart2_s17)

end Collatz.RiseCapsR3.Cap8903.T027
