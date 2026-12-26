import Collatz.RiseCapsR3.Cap22633.T054Tab
import Collatz.RiseCapsR3.Cap22633.T053R03

namespace Collatz.RiseCapsR3.Cap22633.T054
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 376 to 394 step 8 as rPart3_s1

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 394 to 412 step 8 as rPart3_s2

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 412 to 430 step 8 as rPart3_s3

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 430 to 448 step 8 as rPart3_s4

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 448 to 466 step 8 as rPart3_s5

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 466 to 484 step 8 as rPart3_s6

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 484 to 502 step 8 as rPart3_s7

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 502 to 520 step 8 as rPart3_s8

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 520 to 538 step 8 as rPart3_s9

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 538 to 556 step 8 as rPart3_s10

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 from 556 to 564 step 8 as rPart3_s11

theorem rPart3 : CertSideR3 pt 22633 22660 6912 384 1791 false 4598 2690 34 8179 11938 5 376 564 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) rPart3_s11))

end Collatz.RiseCapsR3.Cap22633.T054
