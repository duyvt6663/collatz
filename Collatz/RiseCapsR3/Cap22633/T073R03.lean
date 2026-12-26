import Collatz.RiseCapsR3.Cap22633.T073Tab
import Collatz.RiseCapsR3.Cap22633.T072R03

namespace Collatz.RiseCapsR3.Cap22633.T073
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 458 to 499 step 18 as rPart3_s1

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 499 to 547 step 21 as rPart3_s2

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 547 to 608 step 26 as rPart3_s3

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 608 to 712 step 35 as rPart3_s4

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 from 712 to 7018 step 95 as rPart3_s5

theorem rPart3 : CertSideR3 pt 22633 22660 1 13056 13056 true 950 556 34 8617 22651 2 458 7018 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) rPart3_s5)

end Collatz.RiseCapsR3.Cap22633.T073
