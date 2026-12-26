import Collatz.RiseCapsR3.Cap22633.T058Tab
import Collatz.RiseCapsR3.Cap22633.T058R02

namespace Collatz.RiseCapsR3.Cap22633.T058
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1095 to 1107 step 5 as rPart6_s1

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1107 to 1119 step 5 as rPart6_s2

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1119 to 1132 step 6 as rPart6_s3

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1132 to 1145 step 6 as rPart6_s4

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1145 to 1159 step 6 as rPart6_s5

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1159 to 1173 step 6 as rPart6_s6

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1173 to 1188 step 6 as rPart6_s7

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1188 to 1203 step 7 as rPart6_s8

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1203 to 1219 step 7 as rPart6_s9

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1219 to 1236 step 8 as rPart6_s10

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1236 to 1254 step 8 as rPart6_s11

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1254 to 1273 step 9 as rPart6_s12

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1273 to 1294 step 9 as rPart6_s13

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1294 to 1317 step 10 as rPart6_s14

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1317 to 1343 step 11 as rPart6_s15

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1343 to 1373 step 13 as rPart6_s16

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1373 to 1412 step 16 as rPart6_s17

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1412 to 1478 step 22 as rPart6_s18

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1478 to 1742 step 60 as rPart6_s19

theorem rPart6 : CertSideR3 pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 1095 1742 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s1 rPart6_s2) (CertSideR3.join rPart6_s3 rPart6_s4)) (CertSideR3.join (CertSideR3.join rPart6_s5 rPart6_s6) (CertSideR3.join rPart6_s7 rPart6_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s9 rPart6_s10) (CertSideR3.join rPart6_s11 rPart6_s12)) (CertSideR3.join (CertSideR3.join rPart6_s13 rPart6_s14) (CertSideR3.join rPart6_s15 rPart6_s16)))) (CertSideR3.join (CertSideR3.join rPart6_s17 rPart6_s18) rPart6_s19))

end Collatz.RiseCapsR3.Cap22633.T058
