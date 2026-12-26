import Collatz.RiseCapsR3.Cap22633.T072Tab
import Collatz.RiseCapsR3.Cap22633.T071R03

namespace Collatz.RiseCapsR3.Cap22633.T072
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 563 to 577 step 6 as rPart3_s1

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 577 to 592 step 7 as rPart3_s2

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 592 to 607 step 7 as rPart3_s3

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 607 to 622 step 7 as rPart3_s4

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 622 to 637 step 7 as rPart3_s5

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 637 to 653 step 7 as rPart3_s6

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 653 to 656 step 7 as rPart3_s7

theorem rPart3 : CertSideR3 pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 563 656 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) rPart3_s7))

end Collatz.RiseCapsR3.Cap22633.T072
