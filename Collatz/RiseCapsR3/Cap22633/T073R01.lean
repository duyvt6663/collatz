import Collatz.RiseCapsR3.Cap22633.T073Tab
import Collatz.RiseCapsR3.Cap22633.T072R01

namespace Collatz.RiseCapsR3.Cap22633.T073
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 0 to 16 step 7 as rPart1_s1

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 16 to 32 step 7 as rPart1_s2

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 32 to 49 step 8 as rPart1_s3

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 49 to 66 step 8 as rPart1_s4

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 66 to 84 step 8 as rPart1_s5

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 84 to 102 step 8 as rPart1_s6

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 102 to 121 step 8 as rPart1_s7

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 121 to 140 step 9 as rPart1_s8

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 140 to 160 step 9 as rPart1_s9

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 160 to 180 step 9 as rPart1_s10

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 180 to 183 step 10 as rPart1_s11

theorem rPart1 : CertSideR3 pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 0 183 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap22633.T073
