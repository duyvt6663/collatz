import Collatz.RiseCapsR3.Cap22633.T067Tab
import Collatz.RiseCapsR3.Cap22633.T067R13

namespace Collatz.RiseCapsR3.Cap22633.T067
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 994 to 1003 step 2 as rPart17_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1003 to 1012 step 2 as rPart17_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1012 to 1021 step 2 as rPart17_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1021 to 1031 step 2 as rPart17_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1031 to 1041 step 2 as rPart17_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1041 to 1051 step 2 as rPart17_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1051 to 1061 step 2 as rPart17_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1061 to 1072 step 2 as rPart17_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1072 to 1083 step 2 as rPart17_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1083 to 1094 step 2 as rPart17_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1094 to 1105 step 2 as rPart17_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1105 to 1117 step 2 as rPart17_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1117 to 1129 step 2 as rPart17_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1129 to 1142 step 2 as rPart17_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 1142 to 1145 step 3 as rPart17_s15

theorem rPart17 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 994 1145 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart17_s1 rPart17_s2) (CertSideR3.join rPart17_s3 rPart17_s4)) (CertSideR3.join (CertSideR3.join rPart17_s5 rPart17_s6) (CertSideR3.join rPart17_s7 rPart17_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart17_s9 rPart17_s10) (CertSideR3.join rPart17_s11 rPart17_s12)) (CertSideR3.join (CertSideR3.join rPart17_s13 rPart17_s14) rPart17_s15)))

end Collatz.RiseCapsR3.Cap22633.T067
