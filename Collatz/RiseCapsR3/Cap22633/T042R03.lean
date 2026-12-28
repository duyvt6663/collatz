import Collatz.RiseCapsR3.Cap22633.T042Tab
import Collatz.RiseCapsR3.Cap22633.T041R03

namespace Collatz.RiseCapsR3.Cap22633.T042
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1004 to 1022 step 8 as rPart3_s1

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1022 to 1040 step 8 as rPart3_s2

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1040 to 1058 step 8 as rPart3_s3

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1058 to 1076 step 8 as rPart3_s4

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1076 to 1094 step 8 as rPart3_s5

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1094 to 1112 step 8 as rPart3_s6

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1112 to 1130 step 8 as rPart3_s7

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1130 to 1148 step 8 as rPart3_s8

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1148 to 1166 step 8 as rPart3_s9

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1166 to 1184 step 8 as rPart3_s10

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1184 to 1202 step 8 as rPart3_s11

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1202 to 1220 step 8 as rPart3_s12

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1220 to 1238 step 8 as rPart3_s13

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1238 to 1256 step 8 as rPart3_s14

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1256 to 1274 step 8 as rPart3_s15

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1274 to 1292 step 8 as rPart3_s16

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1292 to 1310 step 8 as rPart3_s17

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1310 to 1328 step 8 as rPart3_s18

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1328 to 1346 step 8 as rPart3_s19

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1346 to 1364 step 8 as rPart3_s20

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1364 to 1382 step 8 as rPart3_s21

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1382 to 1400 step 8 as rPart3_s22

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1400 to 1418 step 8 as rPart3_s23

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1418 to 1436 step 8 as rPart3_s24

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1436 to 1450 step 8 as rPart3_s25

theorem rPart3 : CertSideR3 pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 1004 1450 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)) (CertSideR3.join (CertSideR3.join rPart3_s21 rPart3_s22) (CertSideR3.join rPart3_s23 rPart3_s24))) rPart3_s25))

end Collatz.RiseCapsR3.Cap22633.T042
