import Collatz.RiseCapsR3.Cap22633.T035Tab
import Collatz.RiseCapsR3.Cap22633.T034R02

namespace Collatz.RiseCapsR3.Cap22633.T035
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 938 to 1013 step 37 as rPart2_s1

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1013 to 1088 step 37 as rPart2_s2

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1088 to 1163 step 37 as rPart2_s3

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1163 to 1238 step 37 as rPart2_s4

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1238 to 1313 step 37 as rPart2_s5

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1313 to 1388 step 37 as rPart2_s6

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1388 to 1463 step 37 as rPart2_s7

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1463 to 1538 step 37 as rPart2_s8

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1538 to 1613 step 37 as rPart2_s9

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1613 to 1688 step 37 as rPart2_s10

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1688 to 1763 step 37 as rPart2_s11

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1763 to 1838 step 37 as rPart2_s12

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1838 to 1842 step 37 as rPart2_s13

theorem rPart2 : CertSideR3 pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 938 1842 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) rPart2_s13))

end Collatz.RiseCapsR3.Cap22633.T035
