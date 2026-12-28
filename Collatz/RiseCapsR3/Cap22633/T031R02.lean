import Collatz.RiseCapsR3.Cap22633.T031Tab
import Collatz.RiseCapsR3.Cap22633.T030R02

namespace Collatz.RiseCapsR3.Cap22633.T031
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 966 to 1041 step 37 as rPart2_s1

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 1041 to 1116 step 37 as rPart2_s2

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 1116 to 1191 step 37 as rPart2_s3

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 1191 to 1266 step 37 as rPart2_s4

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 1266 to 1341 step 37 as rPart2_s5

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 1341 to 1416 step 37 as rPart2_s6

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 1416 to 1491 step 37 as rPart2_s7

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 1491 to 1566 step 37 as rPart2_s8

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 1566 to 1641 step 37 as rPart2_s9

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 1641 to 1716 step 37 as rPart2_s10

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 1716 to 1791 step 37 as rPart2_s11

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 1791 to 1866 step 37 as rPart2_s12

r3SideRPart pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 from 1866 to 1898 step 37 as rPart2_s13

theorem rPart2 : CertSideR3 pt 22633 22660 160 64 383 false 136 80 34 22 11301 3 966 1898 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) rPart2_s13))

end Collatz.RiseCapsR3.Cap22633.T031
