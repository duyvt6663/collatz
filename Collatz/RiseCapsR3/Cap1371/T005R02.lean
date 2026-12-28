import Collatz.RiseCapsR3.Cap1371.T005Tab

namespace Collatz.RiseCapsR3.Cap1371.T005
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 565 to 597 step 15 as rPart2_s1

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 597 to 631 step 16 as rPart2_s2

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 631 to 666 step 16 as rPart2_s3

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 666 to 703 step 17 as rPart2_s4

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 703 to 742 step 18 as rPart2_s5

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 742 to 784 step 20 as rPart2_s6

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 784 to 830 step 21 as rPart2_s7

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 830 to 880 step 23 as rPart2_s8

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 880 to 936 step 26 as rPart2_s9

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 936 to 1001 step 29 as rPart2_s10

r3SideRPart pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 from 1001 to 1024 step 35 as rPart2_s11

theorem rPart2 : CertSideR3 pt 1371 1390 1 64 64 true 35 21 29 18 1389 1 565 1024 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap1371.T005
