import Collatz.RiseCapsR3.Cap3499.T015Tab
import Collatz.RiseCapsR3.Cap3499.T014R04

namespace Collatz.RiseCapsR3.Cap3499.T015
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 900 to 928 step 13 as rPart4_s1

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 928 to 957 step 13 as rPart4_s2

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 957 to 987 step 14 as rPart4_s3

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 987 to 1018 step 14 as rPart4_s4

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 1018 to 1050 step 15 as rPart4_s5

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 1050 to 1084 step 16 as rPart4_s6

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 1084 to 1119 step 16 as rPart4_s7

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 1119 to 1156 step 17 as rPart4_s8

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 1156 to 1195 step 18 as rPart4_s9

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 1195 to 1237 step 20 as rPart4_s10

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 1237 to 1283 step 21 as rPart4_s11

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 1283 to 1333 step 23 as rPart4_s12

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 1333 to 1389 step 26 as rPart4_s13

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 1389 to 1454 step 29 as rPart4_s14

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 1454 to 1535 step 35 as rPart4_s15

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 1535 to 1658 step 46 as rPart4_s16

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 from 1658 to 2024 step 89 as rPart4_s17

theorem rPart4 : CertSideR3 pt 3499 3519 1 384 384 true 234 137 34 1494 3517 1 900 2024 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) rPart4_s17)

end Collatz.RiseCapsR3.Cap3499.T015
