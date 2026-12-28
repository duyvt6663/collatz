import Collatz.RiseCapsR3.Cap3499.T015Tab
import Collatz.RiseCapsR3.Cap3499.T014R02

namespace Collatz.RiseCapsR3.Cap3499.T015
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 241 to 257 step 7 as rPart2_s1

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 257 to 273 step 7 as rPart2_s2

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 273 to 289 step 7 as rPart2_s3

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 289 to 306 step 7 as rPart2_s4

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 306 to 323 step 8 as rPart2_s5

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 323 to 340 step 8 as rPart2_s6

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 340 to 357 step 8 as rPart2_s7

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 357 to 374 step 8 as rPart2_s8

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 374 to 392 step 8 as rPart2_s9

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 392 to 410 step 8 as rPart2_s10

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 410 to 428 step 8 as rPart2_s11

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 428 to 446 step 8 as rPart2_s12

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 446 to 464 step 8 as rPart2_s13

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 464 to 483 step 9 as rPart2_s14

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 483 to 502 step 9 as rPart2_s15

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 502 to 521 step 9 as rPart2_s16

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 521 to 527 step 9 as rPart2_s17

theorem rPart2 : CertSideR3 pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 241 527 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) rPart2_s17)

end Collatz.RiseCapsR3.Cap3499.T015
