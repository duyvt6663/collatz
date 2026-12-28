import Collatz.RiseCapsR3.Cap3499.T010Tab
import Collatz.RiseCapsR3.Cap3499.T009R02

namespace Collatz.RiseCapsR3.Cap3499.T010
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 1881 to 2058 step 88 as rPart2_s1

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 2058 to 2235 step 88 as rPart2_s2

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 2235 to 2412 step 88 as rPart2_s3

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 2412 to 2589 step 88 as rPart2_s4

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 2589 to 2766 step 88 as rPart2_s5

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 2766 to 2943 step 88 as rPart2_s6

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 2943 to 3120 step 88 as rPart2_s7

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 3120 to 3297 step 88 as rPart2_s8

r3SideRPart pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 from 3297 to 3434 step 88 as rPart2_s9

theorem rPart2 : CertSideR3 pt 3499 3519 64 24 159 false 48 29 32 21 3454 1 1881 3434 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) rPart2_s9)

end Collatz.RiseCapsR3.Cap3499.T010
