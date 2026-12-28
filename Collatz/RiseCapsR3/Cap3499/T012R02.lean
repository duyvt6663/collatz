import Collatz.RiseCapsR3.Cap3499.T012Tab
import Collatz.RiseCapsR3.Cap3499.T010R01

namespace Collatz.RiseCapsR3.Cap3499.T012
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 1187 to 1295 step 53 as rPart2_s1

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 1295 to 1403 step 53 as rPart2_s2

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 1403 to 1511 step 53 as rPart2_s3

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 1511 to 1619 step 53 as rPart2_s4

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 1619 to 1727 step 53 as rPart2_s5

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 1727 to 1835 step 53 as rPart2_s6

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 1835 to 1943 step 53 as rPart2_s7

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 1943 to 2051 step 53 as rPart2_s8

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 2051 to 2159 step 53 as rPart2_s9

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 2159 to 2267 step 53 as rPart2_s10

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 2267 to 2304 step 53 as rPart2_s11

theorem rPart2 : CertSideR3 pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 1187 2304 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap3499.T012
