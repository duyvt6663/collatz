import Collatz.RiseCapsR3.Cap22633.T065Tab
import Collatz.RiseCapsR3.Cap22633.T065R06

namespace Collatz.RiseCapsR3.Cap22633.T065
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1074 to 1077 step 1 as rPart10_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1077 to 1080 step 1 as rPart10_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1080 to 1083 step 1 as rPart10_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1083 to 1086 step 1 as rPart10_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1086 to 1089 step 1 as rPart10_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1089 to 1092 step 1 as rPart10_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1092 to 1095 step 1 as rPart10_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1095 to 1098 step 1 as rPart10_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1098 to 1101 step 1 as rPart10_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1101 to 1104 step 1 as rPart10_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1104 to 1107 step 1 as rPart10_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1107 to 1110 step 1 as rPart10_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1110 to 1113 step 1 as rPart10_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1113 to 1116 step 1 as rPart10_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1116 to 1119 step 1 as rPart10_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1119 to 1122 step 1 as rPart10_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1122 to 1125 step 1 as rPart10_s17

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1125 to 1128 step 1 as rPart10_s18

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1128 to 1131 step 1 as rPart10_s19

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1131 to 1134 step 1 as rPart10_s20

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1134 to 1137 step 1 as rPart10_s21

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1137 to 1140 step 1 as rPart10_s22

theorem rPart10 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 1074 1140 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart10_s1 rPart10_s2) (CertSideR3.join rPart10_s3 rPart10_s4)) (CertSideR3.join (CertSideR3.join rPart10_s5 rPart10_s6) (CertSideR3.join rPart10_s7 rPart10_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart10_s9 rPart10_s10) (CertSideR3.join rPart10_s11 rPart10_s12)) (CertSideR3.join (CertSideR3.join rPart10_s13 rPart10_s14) (CertSideR3.join rPart10_s15 rPart10_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart10_s17 rPart10_s18) (CertSideR3.join rPart10_s19 rPart10_s20)) (CertSideR3.join rPart10_s21 rPart10_s22)))

end Collatz.RiseCapsR3.Cap22633.T065
