import Collatz.RiseCapsR3.Cap22633.T072Tab
import Collatz.RiseCapsR3.Cap22633.T071R04

namespace Collatz.RiseCapsR3.Cap22633.T072
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 398 to 417 step 9 as rPart2_s1

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 417 to 435 step 8 as rPart2_s2

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 435 to 453 step 8 as rPart2_s3

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 453 to 470 step 8 as rPart2_s4

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 470 to 486 step 7 as rPart2_s5

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 486 to 502 step 7 as rPart2_s6

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 502 to 517 step 7 as rPart2_s7

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 517 to 532 step 7 as rPart2_s8

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 532 to 547 step 6 as rPart2_s9

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 547 to 561 step 6 as rPart2_s10

r3SideRPart pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 from 561 to 563 step 6 as rPart2_s11

theorem rPart2 : CertSideR3 pt 22633 22660 1 13056 13056 true 950 556 34 7305 8616 2 398 563 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap22633.T072
