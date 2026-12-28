import Collatz.RiseCapsR3.Cap22633.T073Tab
import Collatz.RiseCapsR3.Cap22633.T072R02

namespace Collatz.RiseCapsR3.Cap22633.T073
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 183 to 204 step 10 as rPart2_s1

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 204 to 226 step 10 as rPart2_s2

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 226 to 249 step 10 as rPart2_s3

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 249 to 273 step 11 as rPart2_s4

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 273 to 298 step 11 as rPart2_s5

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 298 to 324 step 12 as rPart2_s6

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 324 to 352 step 13 as rPart2_s7

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 352 to 382 step 14 as rPart2_s8

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 382 to 414 step 15 as rPart2_s9

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 414 to 449 step 16 as rPart2_s10

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 449 to 458 step 18 as rPart2_s11

theorem rPart2 : CertSideR3 pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 183 458 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap22633.T073
