import Collatz.RiseCapsR3.Cap22633.T032Tab
import Collatz.RiseCapsR3.Cap22633.T031R02

namespace Collatz.RiseCapsR3.Cap22633.T032
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 930 to 1005 step 24 as rPart2_s1

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 1005 to 1080 step 24 as rPart2_s2

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 1080 to 1155 step 24 as rPart2_s3

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 1155 to 1230 step 24 as rPart2_s4

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 1230 to 1305 step 24 as rPart2_s5

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 1305 to 1380 step 24 as rPart2_s6

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 1380 to 1455 step 24 as rPart2_s7

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 1455 to 1530 step 24 as rPart2_s8

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 1530 to 1605 step 24 as rPart2_s9

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 1605 to 1680 step 24 as rPart2_s10

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 1680 to 1755 step 24 as rPart2_s11

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 1755 to 1830 step 24 as rPart2_s12

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 from 1830 to 1860 step 24 as rPart2_s13

theorem rPart2 : CertSideR3 pt 22633 22660 160 64 383 false 136 80 34 11302 22492 3 930 1860 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) rPart2_s13))

end Collatz.RiseCapsR3.Cap22633.T032
