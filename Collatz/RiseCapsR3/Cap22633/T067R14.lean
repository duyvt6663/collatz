import Collatz.RiseCapsR3.Cap22633.T067Tab
import Collatz.RiseCapsR3.Cap22633.T067R10

namespace Collatz.RiseCapsR3.Cap22633.T067
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 703 to 709 step 2 as rPart14_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 709 to 715 step 2 as rPart14_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 715 to 721 step 2 as rPart14_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 721 to 727 step 2 as rPart14_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 727 to 733 step 2 as rPart14_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 733 to 739 step 2 as rPart14_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 739 to 745 step 2 as rPart14_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 745 to 751 step 2 as rPart14_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 751 to 757 step 2 as rPart14_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 757 to 763 step 2 as rPart14_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 763 to 769 step 2 as rPart14_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 769 to 775 step 2 as rPart14_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 775 to 781 step 2 as rPart14_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 781 to 786 step 2 as rPart14_s14

theorem rPart14 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 703 786 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart14_s1 rPart14_s2) (CertSideR3.join rPart14_s3 rPart14_s4)) (CertSideR3.join (CertSideR3.join rPart14_s5 rPart14_s6) (CertSideR3.join rPart14_s7 rPart14_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart14_s9 rPart14_s10) (CertSideR3.join rPart14_s11 rPart14_s12)) (CertSideR3.join rPart14_s13 rPart14_s14)))

end Collatz.RiseCapsR3.Cap22633.T067
