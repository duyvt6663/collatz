import Collatz.RiseCapsR3.Cap3499.T015Tab

namespace Collatz.RiseCapsR3.Cap3499.T015
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 527 to 547 step 9 as rPart3_s1

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 547 to 567 step 9 as rPart3_s2

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 567 to 587 step 9 as rPart3_s3

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 587 to 608 step 9 as rPart3_s4

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 608 to 629 step 10 as rPart3_s5

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 629 to 650 step 10 as rPart3_s6

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 650 to 672 step 10 as rPart3_s7

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 672 to 694 step 10 as rPart3_s8

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 694 to 717 step 10 as rPart3_s9

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 717 to 740 step 11 as rPart3_s10

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 740 to 764 step 11 as rPart3_s11

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 764 to 788 step 11 as rPart3_s12

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 788 to 813 step 11 as rPart3_s13

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 813 to 838 step 12 as rPart3_s14

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 838 to 864 step 12 as rPart3_s15

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 864 to 891 step 12 as rPart3_s16

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 891 to 900 step 13 as rPart3_s17

theorem rPart3 : CertSideR3 pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 527 900 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) rPart3_s17)

end Collatz.RiseCapsR3.Cap3499.T015
