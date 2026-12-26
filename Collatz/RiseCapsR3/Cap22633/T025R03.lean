import Collatz.RiseCapsR3.Cap22633.T025Tab
import Collatz.RiseCapsR3.Cap22633.T024R03

namespace Collatz.RiseCapsR3.Cap22633.T025
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 24 63 false 1141 668 34 22 20860 1 from 12513 to 13113 step 128 as rPart3_s1

r3SideRPart pt 22633 22660 1792 24 63 false 1141 668 34 22 20860 1 from 13113 to 13713 step 128 as rPart3_s2

r3SideRPart pt 22633 22660 1792 24 63 false 1141 668 34 22 20860 1 from 13713 to 14313 step 128 as rPart3_s3

r3SideRPart pt 22633 22660 1792 24 63 false 1141 668 34 22 20860 1 from 14313 to 14913 step 128 as rPart3_s4

r3SideRPart pt 22633 22660 1792 24 63 false 1141 668 34 22 20860 1 from 14913 to 15513 step 128 as rPart3_s5

r3SideRPart pt 22633 22660 1792 24 63 false 1141 668 34 22 20860 1 from 15513 to 16113 step 128 as rPart3_s6

r3SideRPart pt 22633 22660 1792 24 63 false 1141 668 34 22 20860 1 from 16113 to 16713 step 128 as rPart3_s7

r3SideRPart pt 22633 22660 1792 24 63 false 1141 668 34 22 20860 1 from 16713 to 17313 step 128 as rPart3_s8

r3SideRPart pt 22633 22660 1792 24 63 false 1141 668 34 22 20860 1 from 17313 to 17913 step 128 as rPart3_s9

r3SideRPart pt 22633 22660 1792 24 63 false 1141 668 34 22 20860 1 from 17913 to 18513 step 128 as rPart3_s10

r3SideRPart pt 22633 22660 1792 24 63 false 1141 668 34 22 20860 1 from 18513 to 18763 step 128 as rPart3_s11

theorem rPart3 : CertSideR3 pt 22633 22660 1792 24 63 false 1141 668 34 22 20860 1 12513 18763 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) rPart3_s11))

end Collatz.RiseCapsR3.Cap22633.T025
