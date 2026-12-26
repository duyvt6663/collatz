import Collatz.RiseCapsR3.Cap22633.T060Tab
import Collatz.RiseCapsR3.Cap22633.T060R02

namespace Collatz.RiseCapsR3.Cap22633.T060
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1040 to 1052 step 5 as rPart6_s1

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1052 to 1064 step 5 as rPart6_s2

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1064 to 1076 step 5 as rPart6_s3

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1076 to 1088 step 5 as rPart6_s4

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1088 to 1100 step 5 as rPart6_s5

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1100 to 1112 step 5 as rPart6_s6

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1112 to 1124 step 5 as rPart6_s7

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1124 to 1136 step 5 as rPart6_s8

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1136 to 1148 step 5 as rPart6_s9

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1148 to 1160 step 5 as rPart6_s10

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1160 to 1172 step 5 as rPart6_s11

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1172 to 1185 step 5 as rPart6_s12

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1185 to 1198 step 6 as rPart6_s13

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1198 to 1212 step 6 as rPart6_s14

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1212 to 1227 step 7 as rPart6_s15

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1227 to 1243 step 7 as rPart6_s16

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1243 to 1261 step 8 as rPart6_s17

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1261 to 1262 step 9 as rPart6_s18

theorem rPart6 : CertSideR3 pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 1040 1262 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s1 rPart6_s2) (CertSideR3.join rPart6_s3 rPart6_s4)) (CertSideR3.join (CertSideR3.join rPart6_s5 rPart6_s6) (CertSideR3.join rPart6_s7 rPart6_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s9 rPart6_s10) (CertSideR3.join rPart6_s11 rPart6_s12)) (CertSideR3.join (CertSideR3.join rPart6_s13 rPart6_s14) (CertSideR3.join rPart6_s15 rPart6_s16)))) (CertSideR3.join rPart6_s17 rPart6_s18))

end Collatz.RiseCapsR3.Cap22633.T060
