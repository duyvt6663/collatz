import Collatz.RiseCapsR3.Cap22633.T059Tab
import Collatz.RiseCapsR3.Cap22633.T058R05

namespace Collatz.RiseCapsR3.Cap22633.T059
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1030 to 1042 step 5 as rPart4_s1

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1042 to 1054 step 5 as rPart4_s2

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1054 to 1066 step 5 as rPart4_s3

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1066 to 1078 step 5 as rPart4_s4

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1078 to 1090 step 5 as rPart4_s5

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1090 to 1102 step 5 as rPart4_s6

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1102 to 1114 step 5 as rPart4_s7

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1114 to 1126 step 5 as rPart4_s8

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1126 to 1138 step 5 as rPart4_s9

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1138 to 1150 step 5 as rPart4_s10

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1150 to 1162 step 5 as rPart4_s11

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1162 to 1174 step 5 as rPart4_s12

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1174 to 1186 step 5 as rPart4_s13

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1186 to 1198 step 5 as rPart4_s14

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1198 to 1210 step 5 as rPart4_s15

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1210 to 1222 step 5 as rPart4_s16

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1222 to 1234 step 5 as rPart4_s17

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1234 to 1246 step 5 as rPart4_s18

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1246 to 1258 step 5 as rPart4_s19

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1258 to 1270 step 5 as rPart4_s20

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1270 to 1282 step 5 as rPart4_s21

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1282 to 1294 step 5 as rPart4_s22

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1294 to 1306 step 5 as rPart4_s23

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1306 to 1318 step 5 as rPart4_s24

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1318 to 1330 step 5 as rPart4_s25

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1330 to 1342 step 5 as rPart4_s26

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1342 to 1344 step 5 as rPart4_s27

theorem rPart4 : CertSideR3 pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 1030 1344 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) (CertSideR3.join rPart4_s19 rPart4_s20)) (CertSideR3.join (CertSideR3.join rPart4_s21 rPart4_s22) (CertSideR3.join rPart4_s23 rPart4_s24))) (CertSideR3.join (CertSideR3.join rPart4_s25 rPart4_s26) rPart4_s27)))

end Collatz.RiseCapsR3.Cap22633.T059
