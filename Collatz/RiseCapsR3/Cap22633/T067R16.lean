import Collatz.RiseCapsR3.Cap22633.T067Tab
import Collatz.RiseCapsR3.Cap22633.T067R12

namespace Collatz.RiseCapsR3.Cap22633.T067
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 881 to 888 step 1 as rPart16_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 888 to 895 step 1 as rPart16_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 895 to 903 step 1 as rPart16_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 903 to 911 step 1 as rPart16_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 911 to 919 step 1 as rPart16_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 919 to 927 step 1 as rPart16_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 927 to 935 step 1 as rPart16_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 935 to 943 step 1 as rPart16_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 943 to 951 step 1 as rPart16_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 951 to 959 step 1 as rPart16_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 959 to 967 step 1 as rPart16_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 967 to 976 step 2 as rPart16_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 976 to 985 step 2 as rPart16_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 985 to 994 step 2 as rPart16_s14

theorem rPart16 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 881 994 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart16_s1 rPart16_s2) (CertSideR3.join rPart16_s3 rPart16_s4)) (CertSideR3.join (CertSideR3.join rPart16_s5 rPart16_s6) (CertSideR3.join rPart16_s7 rPart16_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart16_s9 rPart16_s10) (CertSideR3.join rPart16_s11 rPart16_s12)) (CertSideR3.join rPart16_s13 rPart16_s14)))

end Collatz.RiseCapsR3.Cap22633.T067
