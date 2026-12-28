import Collatz.RiseCapsR3.Cap22633.T065Tab
import Collatz.RiseCapsR3.Cap22633.T065R07

namespace Collatz.RiseCapsR3.Cap22633.T065
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1140 to 1143 step 1 as rPart11_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1143 to 1146 step 1 as rPart11_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1146 to 1149 step 1 as rPart11_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1149 to 1152 step 1 as rPart11_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1152 to 1155 step 1 as rPart11_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1155 to 1158 step 1 as rPart11_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1158 to 1161 step 1 as rPart11_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1161 to 1164 step 1 as rPart11_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1164 to 1167 step 1 as rPart11_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1167 to 1170 step 1 as rPart11_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1170 to 1173 step 1 as rPart11_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1173 to 1176 step 1 as rPart11_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1176 to 1179 step 1 as rPart11_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1179 to 1182 step 1 as rPart11_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1182 to 1185 step 1 as rPart11_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1185 to 1188 step 1 as rPart11_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1188 to 1191 step 1 as rPart11_s17

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1191 to 1194 step 1 as rPart11_s18

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1194 to 1197 step 1 as rPart11_s19

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1197 to 1200 step 1 as rPart11_s20

theorem rPart11 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 1140 1200 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart11_s1 rPart11_s2) (CertSideR3.join rPart11_s3 rPart11_s4)) (CertSideR3.join (CertSideR3.join rPart11_s5 rPart11_s6) (CertSideR3.join rPart11_s7 rPart11_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart11_s9 rPart11_s10) (CertSideR3.join rPart11_s11 rPart11_s12)) (CertSideR3.join (CertSideR3.join rPart11_s13 rPart11_s14) (CertSideR3.join rPart11_s15 rPart11_s16)))) (CertSideR3.join (CertSideR3.join rPart11_s17 rPart11_s18) (CertSideR3.join rPart11_s19 rPart11_s20)))

end Collatz.RiseCapsR3.Cap22633.T065
