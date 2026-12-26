import Collatz.RiseCapsR3.Cap22633.T057Tab
import Collatz.RiseCapsR3.Cap22633.T057R01

namespace Collatz.RiseCapsR3.Cap22633.T057
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1064 to 1076 step 5 as rPart5_s1

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1076 to 1088 step 5 as rPart5_s2

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1088 to 1100 step 5 as rPart5_s3

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1100 to 1112 step 5 as rPart5_s4

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1112 to 1124 step 5 as rPart5_s5

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1124 to 1136 step 5 as rPart5_s6

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1136 to 1148 step 5 as rPart5_s7

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1148 to 1160 step 5 as rPart5_s8

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1160 to 1172 step 5 as rPart5_s9

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1172 to 1184 step 5 as rPart5_s10

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1184 to 1196 step 5 as rPart5_s11

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1196 to 1208 step 5 as rPart5_s12

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1208 to 1220 step 5 as rPart5_s13

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1220 to 1232 step 5 as rPart5_s14

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1232 to 1244 step 5 as rPart5_s15

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1244 to 1256 step 5 as rPart5_s16

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1256 to 1268 step 5 as rPart5_s17

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1268 to 1280 step 5 as rPart5_s18

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1280 to 1292 step 5 as rPart5_s19

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1292 to 1304 step 5 as rPart5_s20

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1304 to 1316 step 5 as rPart5_s21

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1316 to 1328 step 5 as rPart5_s22

theorem rPart5 : CertSideR3 pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 1064 1328 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s1 rPart5_s2) (CertSideR3.join rPart5_s3 rPart5_s4)) (CertSideR3.join (CertSideR3.join rPart5_s5 rPart5_s6) (CertSideR3.join rPart5_s7 rPart5_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s9 rPart5_s10) (CertSideR3.join rPart5_s11 rPart5_s12)) (CertSideR3.join (CertSideR3.join rPart5_s13 rPart5_s14) (CertSideR3.join rPart5_s15 rPart5_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s17 rPart5_s18) (CertSideR3.join rPart5_s19 rPart5_s20)) (CertSideR3.join rPart5_s21 rPart5_s22)))

end Collatz.RiseCapsR3.Cap22633.T057
