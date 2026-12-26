import Collatz.RiseCapsR3.Cap3499.T010Tab
import Collatz.RiseCapsR3.Cap3499.T009R01

namespace Collatz.RiseCapsR3.Cap3499.T010
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 0 to 219 step 88 as rPart1_s1

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 219 to 396 step 88 as rPart1_s2

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 396 to 573 step 88 as rPart1_s3

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 573 to 750 step 88 as rPart1_s4

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 750 to 927 step 88 as rPart1_s5

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 927 to 1104 step 88 as rPart1_s6

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 1104 to 1281 step 88 as rPart1_s7

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 1281 to 1458 step 88 as rPart1_s8

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 1458 to 1635 step 88 as rPart1_s9

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 1635 to 1812 step 88 as rPart1_s10

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 1812 to 1881 step 88 as rPart1_s11

theorem rPart1 : CertSideR3 pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 0 1881 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap3499.T010
