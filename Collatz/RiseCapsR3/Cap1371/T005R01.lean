import Collatz.RiseCapsR3.Cap1371.T005Tab
import Collatz.RiseCapsR3.Cap1371.Cutoffs02

namespace Collatz.RiseCapsR3.Cap1371.T005
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 0 to 175 step 43 as rPart1_s1

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 175 to 247 step 30 as rPart1_s2

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 247 to 303 step 25 as rPart1_s3

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 303 to 350 step 21 as rPart1_s4

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 350 to 391 step 19 as rPart1_s5

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 391 to 428 step 17 as rPart1_s6

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 428 to 463 step 16 as rPart1_s7

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 463 to 495 step 15 as rPart1_s8

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 495 to 525 step 14 as rPart1_s9

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 525 to 556 step 14 as rPart1_s10

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 556 to 565 step 15 as rPart1_s11

theorem rPart1 : CertSideR3 pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 0 565 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap1371.T005
