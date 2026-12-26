import Collatz.RiseCapsR3.Cap22633.T050Tab
import Collatz.RiseCapsR3.Cap22633.T049R05

namespace Collatz.RiseCapsR3.Cap22633.T050
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1049 to 1067 step 8 as rPart4_s1

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1067 to 1085 step 8 as rPart4_s2

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1085 to 1103 step 8 as rPart4_s3

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1103 to 1121 step 8 as rPart4_s4

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1121 to 1139 step 8 as rPart4_s5

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1139 to 1157 step 8 as rPart4_s6

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1157 to 1175 step 8 as rPart4_s7

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1175 to 1193 step 8 as rPart4_s8

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1193 to 1211 step 8 as rPart4_s9

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1211 to 1229 step 8 as rPart4_s10

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1229 to 1247 step 8 as rPart4_s11

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1247 to 1265 step 8 as rPart4_s12

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1265 to 1283 step 8 as rPart4_s13

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1283 to 1301 step 8 as rPart4_s14

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1301 to 1319 step 8 as rPart4_s15

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1319 to 1337 step 8 as rPart4_s16

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1337 to 1355 step 8 as rPart4_s17

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1355 to 1373 step 8 as rPart4_s18

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1373 to 1376 step 8 as rPart4_s19

theorem rPart4 : CertSideR3 pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 1049 1376 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) rPart4_s19))

end Collatz.RiseCapsR3.Cap22633.T050
