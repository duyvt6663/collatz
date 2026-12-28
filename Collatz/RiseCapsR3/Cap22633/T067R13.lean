import Collatz.RiseCapsR3.Cap22633.T067Tab
import Collatz.RiseCapsR3.Cap22633.T067R09

namespace Collatz.RiseCapsR3.Cap22633.T067
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 628 to 633 step 1 as rPart13_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 633 to 638 step 1 as rPart13_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 638 to 643 step 1 as rPart13_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 643 to 648 step 1 as rPart13_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 648 to 653 step 1 as rPart13_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 653 to 658 step 1 as rPart13_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 658 to 663 step 1 as rPart13_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 663 to 668 step 1 as rPart13_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 668 to 674 step 1 as rPart13_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 674 to 680 step 1 as rPart13_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 680 to 686 step 1 as rPart13_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 686 to 692 step 1 as rPart13_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 692 to 698 step 1 as rPart13_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 698 to 703 step 1 as rPart13_s14

theorem rPart13 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 628 703 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart13_s1 rPart13_s2) (CertSideR3.join rPart13_s3 rPart13_s4)) (CertSideR3.join (CertSideR3.join rPart13_s5 rPart13_s6) (CertSideR3.join rPart13_s7 rPart13_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart13_s9 rPart13_s10) (CertSideR3.join rPart13_s11 rPart13_s12)) (CertSideR3.join rPart13_s13 rPart13_s14)))

end Collatz.RiseCapsR3.Cap22633.T067
