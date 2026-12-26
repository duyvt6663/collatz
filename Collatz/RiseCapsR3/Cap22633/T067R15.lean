import Collatz.RiseCapsR3.Cap22633.T067Tab
import Collatz.RiseCapsR3.Cap22633.T067R11

namespace Collatz.RiseCapsR3.Cap22633.T067
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 786 to 792 step 2 as rPart15_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 792 to 798 step 2 as rPart15_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 798 to 805 step 2 as rPart15_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 805 to 812 step 3 as rPart15_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 812 to 819 step 3 as rPart15_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 819 to 826 step 3 as rPart15_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 826 to 833 step 3 as rPart15_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 833 to 840 step 3 as rPart15_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 840 to 847 step 3 as rPart15_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 847 to 854 step 3 as rPart15_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 854 to 861 step 3 as rPart15_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 861 to 868 step 3 as rPart15_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 868 to 875 step 3 as rPart15_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 875 to 881 step 3 as rPart15_s14

theorem rPart15 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 786 881 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart15_s1 rPart15_s2) (CertSideR3.join rPart15_s3 rPart15_s4)) (CertSideR3.join (CertSideR3.join rPart15_s5 rPart15_s6) (CertSideR3.join rPart15_s7 rPart15_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart15_s9 rPart15_s10) (CertSideR3.join rPart15_s11 rPart15_s12)) (CertSideR3.join rPart15_s13 rPart15_s14)))

end Collatz.RiseCapsR3.Cap22633.T067
