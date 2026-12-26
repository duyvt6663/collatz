import Collatz.RiseCapsR3.Cap22633.T067Tab
import Collatz.RiseCapsR3.Cap22633.T067R08

namespace Collatz.RiseCapsR3.Cap22633.T067
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 495 to 500 step 2 as rPart11_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 500 to 505 step 2 as rPart11_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 505 to 510 step 2 as rPart11_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 510 to 515 step 2 as rPart11_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 515 to 520 step 2 as rPart11_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 520 to 525 step 2 as rPart11_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 525 to 530 step 2 as rPart11_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 530 to 535 step 2 as rPart11_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 535 to 540 step 2 as rPart11_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 540 to 545 step 2 as rPart11_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 545 to 550 step 2 as rPart11_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 550 to 555 step 2 as rPart11_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 555 to 559 step 2 as rPart11_s13

theorem rPart11 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 495 559 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart11_s1 rPart11_s2) (CertSideR3.join rPart11_s3 rPart11_s4)) (CertSideR3.join (CertSideR3.join rPart11_s5 rPart11_s6) (CertSideR3.join rPart11_s7 rPart11_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart11_s9 rPart11_s10) (CertSideR3.join rPart11_s11 rPart11_s12)) rPart11_s13))

end Collatz.RiseCapsR3.Cap22633.T067
