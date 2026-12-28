import Collatz.RiseCapsR3.Cap3499.T015Tab
import Collatz.RiseCapsR3.Cap3499.T014R01

namespace Collatz.RiseCapsR3.Cap3499.T015
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 0 to 14 step 6 as rPart1_s1

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 14 to 28 step 6 as rPart1_s2

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 28 to 42 step 6 as rPart1_s3

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 42 to 56 step 6 as rPart1_s4

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 56 to 70 step 6 as rPart1_s5

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 70 to 84 step 6 as rPart1_s6

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 84 to 99 step 7 as rPart1_s7

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 99 to 114 step 7 as rPart1_s8

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 114 to 129 step 7 as rPart1_s9

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 129 to 144 step 7 as rPart1_s10

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 144 to 159 step 7 as rPart1_s11

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 159 to 174 step 7 as rPart1_s12

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 174 to 189 step 7 as rPart1_s13

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 189 to 205 step 7 as rPart1_s14

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 205 to 221 step 7 as rPart1_s15

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 221 to 237 step 7 as rPart1_s16

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 237 to 241 step 7 as rPart1_s17

theorem rPart1 : CertSideR3 pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 0 241 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) rPart1_s17)

end Collatz.RiseCapsR3.Cap3499.T015
