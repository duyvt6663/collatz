import Collatz.RiseCapsR3.Cap3499.T012Tab

namespace Collatz.RiseCapsR3.Cap3499.T012
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 0 to 178 step 53 as rPart1_s1

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 178 to 286 step 53 as rPart1_s2

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 286 to 394 step 53 as rPart1_s3

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 394 to 502 step 53 as rPart1_s4

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 502 to 610 step 53 as rPart1_s5

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 610 to 718 step 53 as rPart1_s6

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 718 to 826 step 53 as rPart1_s7

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 826 to 934 step 53 as rPart1_s8

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 934 to 1042 step 53 as rPart1_s9

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 1042 to 1150 step 53 as rPart1_s10

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 1150 to 1187 step 53 as rPart1_s11

theorem rPart1 : CertSideR3 pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 0 1187 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap3499.T012
