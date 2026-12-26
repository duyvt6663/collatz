import Collatz.RiseCapsR3.Cap22633.T072Tab

namespace Collatz.RiseCapsR3.Cap22633.T072
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 0 to 124 step 30 as rPart1_s1

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 124 to 175 step 21 as rPart1_s2

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 175 to 214 step 17 as rPart1_s3

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 214 to 247 step 15 as rPart1_s4

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 247 to 276 step 13 as rPart1_s5

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 276 to 303 step 12 as rPart1_s6

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 303 to 328 step 11 as rPart1_s7

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 328 to 351 step 10 as rPart1_s8

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 351 to 372 step 10 as rPart1_s9

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 372 to 392 step 9 as rPart1_s10

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 392 to 398 step 9 as rPart1_s11

theorem rPart1 : CertSideR3 pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 0 398 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap22633.T072
