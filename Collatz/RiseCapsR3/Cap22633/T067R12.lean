import Collatz.RiseCapsR3.Cap22633.T067Tab
import Collatz.RiseCapsR3.Cap22633.T067R07

namespace Collatz.RiseCapsR3.Cap22633.T067
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 559 to 564 step 2 as rPart12_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 564 to 569 step 2 as rPart12_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 569 to 574 step 2 as rPart12_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 574 to 579 step 2 as rPart12_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 579 to 584 step 2 as rPart12_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 584 to 589 step 2 as rPart12_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 589 to 594 step 2 as rPart12_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 594 to 599 step 2 as rPart12_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 599 to 604 step 2 as rPart12_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 604 to 609 step 2 as rPart12_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 609 to 614 step 2 as rPart12_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 614 to 619 step 2 as rPart12_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 619 to 624 step 2 as rPart12_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 624 to 628 step 2 as rPart12_s14

theorem rPart12 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 559 628 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart12_s1 rPart12_s2) (CertSideR3.join rPart12_s3 rPart12_s4)) (CertSideR3.join (CertSideR3.join rPart12_s5 rPart12_s6) (CertSideR3.join rPart12_s7 rPart12_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart12_s9 rPart12_s10) (CertSideR3.join rPart12_s11 rPart12_s12)) (CertSideR3.join rPart12_s13 rPart12_s14)))

end Collatz.RiseCapsR3.Cap22633.T067
