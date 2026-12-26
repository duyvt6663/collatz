import Collatz.RiseCapsR3.Cap22633.T055Tab
import Collatz.RiseCapsR3.Cap22633.T054R03

namespace Collatz.RiseCapsR3.Cap22633.T055
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 382 to 400 step 8 as rPart3_s1

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 400 to 418 step 8 as rPart3_s2

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 418 to 436 step 8 as rPart3_s3

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 436 to 454 step 8 as rPart3_s4

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 454 to 472 step 8 as rPart3_s5

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 472 to 490 step 8 as rPart3_s6

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 490 to 508 step 8 as rPart3_s7

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 508 to 526 step 8 as rPart3_s8

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 526 to 544 step 8 as rPart3_s9

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 544 to 562 step 8 as rPart3_s10

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 562 to 573 step 8 as rPart3_s11

theorem rPart3 : CertSideR3 pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 382 573 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) rPart3_s11))

end Collatz.RiseCapsR3.Cap22633.T055
