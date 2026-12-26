import Collatz.RiseCapsR3.Cap8903.T027Tab
import Collatz.RiseCapsR3.Cap8903.T026R03

namespace Collatz.RiseCapsR3.Cap8903.T027
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 345 to 350 step 2 as rPart3_s1

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 350 to 355 step 2 as rPart3_s2

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 355 to 360 step 2 as rPart3_s3

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 360 to 365 step 2 as rPart3_s4

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 365 to 370 step 2 as rPart3_s5

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 370 to 375 step 2 as rPart3_s6

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 375 to 380 step 2 as rPart3_s7

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 380 to 385 step 2 as rPart3_s8

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 385 to 390 step 2 as rPart3_s9

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 390 to 395 step 2 as rPart3_s10

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 395 to 400 step 2 as rPart3_s11

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 400 to 405 step 2 as rPart3_s12

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 405 to 410 step 2 as rPart3_s13

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 410 to 415 step 2 as rPart3_s14

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 415 to 420 step 2 as rPart3_s15

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 420 to 425 step 2 as rPart3_s16

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 425 to 428 step 2 as rPart3_s17

theorem rPart3 : CertSideR3 pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 345 428 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) rPart3_s17)

end Collatz.RiseCapsR3.Cap8903.T027
