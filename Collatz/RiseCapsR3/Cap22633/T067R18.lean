import Collatz.RiseCapsR3.Cap22633.T067Tab
import Collatz.RiseCapsR3.Cap22633.T067R14

namespace Collatz.RiseCapsR3.Cap22633.T067
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1145 to 1158 step 6 as rPart18_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1158 to 1172 step 6 as rPart18_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1172 to 1186 step 6 as rPart18_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1186 to 1201 step 7 as rPart18_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1201 to 1217 step 7 as rPart18_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1217 to 1234 step 8 as rPart18_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1234 to 1252 step 8 as rPart18_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1252 to 1272 step 9 as rPart18_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1272 to 1294 step 10 as rPart18_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1294 to 1320 step 11 as rPart18_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1320 to 1351 step 13 as rPart18_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1351 to 1394 step 17 as rPart18_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1394 to 1868 step 28 as rPart18_s13

theorem rPart18 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 1145 1868 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart18_s1 rPart18_s2) (CertSideR3.join rPart18_s3 rPart18_s4)) (CertSideR3.join (CertSideR3.join rPart18_s5 rPart18_s6) (CertSideR3.join rPart18_s7 rPart18_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart18_s9 rPart18_s10) (CertSideR3.join rPart18_s11 rPart18_s12)) rPart18_s13))

end Collatz.RiseCapsR3.Cap22633.T067
