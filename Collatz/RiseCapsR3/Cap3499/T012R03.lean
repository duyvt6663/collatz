import Collatz.RiseCapsR3.Cap3499.T012Tab
import Collatz.RiseCapsR3.Cap3499.T010R02

namespace Collatz.RiseCapsR3.Cap3499.T012
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 2304 to 2412 step 53 as rPart3_s1

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 2412 to 2520 step 53 as rPart3_s2

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 2520 to 2628 step 53 as rPart3_s3

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 2628 to 2736 step 53 as rPart3_s4

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 2736 to 2844 step 53 as rPart3_s5

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 2844 to 2952 step 53 as rPart3_s6

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 2952 to 3060 step 53 as rPart3_s7

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 3060 to 3168 step 53 as rPart3_s8

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 3168 to 3314 step 53 as rPart3_s9

r3SideRPart pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 from 3314 to 3496 step 128 as rPart3_s10

theorem rPart3 : CertSideR3 pt 3499 3519 1 160 383 false 93 55 34 22 3517 1 2304 3496 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join rPart3_s9 rPart3_s10))

end Collatz.RiseCapsR3.Cap3499.T012
