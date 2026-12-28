import Collatz.RiseCapsR3.Cap14197.T029Tab

namespace Collatz.RiseCapsR3.Cap14197.T029
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1094 to 1112 step 5 as rPart4_s1

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1112 to 1130 step 5 as rPart4_s2

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1130 to 1148 step 5 as rPart4_s3

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1148 to 1166 step 5 as rPart4_s4

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1166 to 1184 step 5 as rPart4_s5

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1184 to 1202 step 5 as rPart4_s6

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1202 to 1220 step 5 as rPart4_s7

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1220 to 1238 step 5 as rPart4_s8

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1238 to 1256 step 5 as rPart4_s9

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1256 to 1274 step 5 as rPart4_s10

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1274 to 1292 step 5 as rPart4_s11

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1292 to 1310 step 5 as rPart4_s12

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1310 to 1328 step 5 as rPart4_s13

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1328 to 1346 step 5 as rPart4_s14

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1346 to 1364 step 5 as rPart4_s15

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1364 to 1382 step 5 as rPart4_s16

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1382 to 1400 step 5 as rPart4_s17

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1400 to 1418 step 5 as rPart4_s18

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1418 to 1436 step 5 as rPart4_s19

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1436 to 1439 step 5 as rPart4_s20

theorem rPart4 : CertSideR3 pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 1094 1439 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) (CertSideR3.join rPart4_s19 rPart4_s20)))

end Collatz.RiseCapsR3.Cap14197.T029
