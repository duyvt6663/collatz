import Collatz.RiseCapsR3.Cap22633.T068Tab
import Collatz.RiseCapsR3.Cap22633.T068R04

namespace Collatz.RiseCapsR3.Cap22633.T068
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 559 to 562 step 1 as rPart8_s1

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 562 to 565 step 1 as rPart8_s2

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 565 to 568 step 1 as rPart8_s3

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 568 to 571 step 1 as rPart8_s4

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 571 to 574 step 1 as rPart8_s5

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 574 to 577 step 1 as rPart8_s6

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 577 to 580 step 1 as rPart8_s7

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 580 to 583 step 1 as rPart8_s8

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 583 to 586 step 1 as rPart8_s9

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 586 to 589 step 1 as rPart8_s10

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 589 to 592 step 1 as rPart8_s11

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 592 to 595 step 1 as rPart8_s12

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 595 to 598 step 1 as rPart8_s13

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 598 to 601 step 1 as rPart8_s14

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 601 to 604 step 1 as rPart8_s15

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 604 to 607 step 1 as rPart8_s16

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 607 to 608 step 1 as rPart8_s17

theorem rPart8 : CertSideR3 pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 559 608 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart8_s1 rPart8_s2) (CertSideR3.join rPart8_s3 rPart8_s4)) (CertSideR3.join (CertSideR3.join rPart8_s5 rPart8_s6) (CertSideR3.join rPart8_s7 rPart8_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart8_s9 rPart8_s10) (CertSideR3.join rPart8_s11 rPart8_s12)) (CertSideR3.join (CertSideR3.join rPart8_s13 rPart8_s14) (CertSideR3.join rPart8_s15 rPart8_s16)))) rPart8_s17)

end Collatz.RiseCapsR3.Cap22633.T068
