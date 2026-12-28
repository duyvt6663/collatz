import Collatz.RiseCapsR3.Cap22633.T065Tab
import Collatz.RiseCapsR3.Cap22633.T063R05

namespace Collatz.RiseCapsR3.Cap22633.T065
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 503 to 508 step 2 as rPart3_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 508 to 513 step 2 as rPart3_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 513 to 518 step 2 as rPart3_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 518 to 523 step 2 as rPart3_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 523 to 528 step 2 as rPart3_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 528 to 533 step 2 as rPart3_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 533 to 538 step 2 as rPart3_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 538 to 543 step 2 as rPart3_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 543 to 548 step 2 as rPart3_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 548 to 553 step 2 as rPart3_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 553 to 558 step 2 as rPart3_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 558 to 563 step 2 as rPart3_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 563 to 568 step 2 as rPart3_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 568 to 573 step 2 as rPart3_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 573 to 578 step 2 as rPart3_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 578 to 583 step 2 as rPart3_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 583 to 588 step 2 as rPart3_s17

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 588 to 593 step 2 as rPart3_s18

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 593 to 598 step 2 as rPart3_s19

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 598 to 603 step 2 as rPart3_s20

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 603 to 608 step 2 as rPart3_s21

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 608 to 613 step 2 as rPart3_s22

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 613 to 616 step 2 as rPart3_s23

theorem rPart3 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 503 616 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)) (CertSideR3.join (CertSideR3.join rPart3_s21 rPart3_s22) rPart3_s23)))

end Collatz.RiseCapsR3.Cap22633.T065
