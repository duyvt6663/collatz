import Collatz.RiseCapsR3.Cap22633.T054Tab
import Collatz.RiseCapsR3.Cap22633.T053R02

namespace Collatz.RiseCapsR3.Cap22633.T054
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 188 to 206 step 8 as rPart2_s1

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 206 to 224 step 8 as rPart2_s2

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 224 to 242 step 8 as rPart2_s3

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 242 to 260 step 8 as rPart2_s4

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 260 to 278 step 8 as rPart2_s5

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 278 to 296 step 8 as rPart2_s6

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 296 to 314 step 8 as rPart2_s7

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 314 to 332 step 8 as rPart2_s8

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 332 to 350 step 8 as rPart2_s9

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 350 to 368 step 8 as rPart2_s10

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 368 to 376 step 8 as rPart2_s11

theorem rPart2 : CertSideR3 pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 188 376 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap22633.T054
