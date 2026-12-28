import Collatz.RiseCapsR3.Cap22633.T067Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.T067R01

namespace Collatz.RiseCapsR3.Cap22633.T067
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 85 to 88 step 1 as rPart3_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 88 to 91 step 1 as rPart3_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 91 to 94 step 1 as rPart3_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 94 to 97 step 1 as rPart3_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 97 to 100 step 1 as rPart3_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 100 to 103 step 1 as rPart3_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 103 to 106 step 1 as rPart3_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 106 to 109 step 1 as rPart3_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 109 to 112 step 1 as rPart3_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 112 to 115 step 1 as rPart3_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 115 to 118 step 1 as rPart3_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 118 to 121 step 1 as rPart3_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 121 to 124 step 1 as rPart3_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 124 to 127 step 1 as rPart3_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 127 to 129 step 1 as rPart3_s15

theorem rPart3 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 85 129 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) rPart3_s15)))

end Collatz.RiseCapsR3.Cap22633.T067
