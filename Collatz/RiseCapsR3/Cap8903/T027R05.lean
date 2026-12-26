import Collatz.RiseCapsR3.Cap8903.T027Tab
import Collatz.RiseCapsR3.Cap8903.T027R03

namespace Collatz.RiseCapsR3.Cap8903.T027
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 525 to 532 step 3 as rPart5_s1

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 532 to 539 step 3 as rPart5_s2

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 539 to 546 step 3 as rPart5_s3

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 546 to 553 step 3 as rPart5_s4

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 553 to 560 step 3 as rPart5_s5

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 560 to 567 step 3 as rPart5_s6

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 567 to 574 step 3 as rPart5_s7

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 574 to 581 step 3 as rPart5_s8

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 581 to 589 step 3 as rPart5_s9

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 589 to 597 step 3 as rPart5_s10

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 597 to 605 step 3 as rPart5_s11

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 605 to 613 step 3 as rPart5_s12

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 613 to 621 step 3 as rPart5_s13

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 621 to 629 step 3 as rPart5_s14

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 629 to 638 step 4 as rPart5_s15

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 638 to 647 step 4 as rPart5_s16

r3SideRPart pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 from 647 to 650 step 4 as rPart5_s17

theorem rPart5 : CertSideR3 pt 8903 8929 896 896 896 true 1123 657 34 19 8026 9 525 650 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s1 rPart5_s2) (CertSideR3.join rPart5_s3 rPart5_s4)) (CertSideR3.join (CertSideR3.join rPart5_s5 rPart5_s6) (CertSideR3.join rPart5_s7 rPart5_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s9 rPart5_s10) (CertSideR3.join rPart5_s11 rPart5_s12)) (CertSideR3.join (CertSideR3.join rPart5_s13 rPart5_s14) (CertSideR3.join rPart5_s15 rPart5_s16)))) rPart5_s17)

end Collatz.RiseCapsR3.Cap8903.T027
