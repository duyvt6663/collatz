import Collatz.RiseCapsR3.Cap14197.T023Tab

namespace Collatz.RiseCapsR3.Cap14197.T023
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 960 to 978 step 8 as rPart4_s1

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 978 to 996 step 8 as rPart4_s2

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 996 to 1014 step 8 as rPart4_s3

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1014 to 1032 step 8 as rPart4_s4

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1032 to 1050 step 8 as rPart4_s5

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1050 to 1068 step 8 as rPart4_s6

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1068 to 1086 step 8 as rPart4_s7

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1086 to 1104 step 8 as rPart4_s8

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1104 to 1122 step 8 as rPart4_s9

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1122 to 1140 step 8 as rPart4_s10

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1140 to 1158 step 8 as rPart4_s11

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1158 to 1178 step 9 as rPart4_s12

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1178 to 1199 step 10 as rPart4_s13

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1199 to 1223 step 10 as rPart4_s14

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1223 to 1250 step 12 as rPart4_s15

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1250 to 1282 step 14 as rPart4_s16

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1282 to 1324 step 17 as rPart4_s17

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 from 1324 to 1463 step 25 as rPart4_s18

theorem rPart4 : CertSideR3 pt 14197 14227 1 384 1791 false 238 140 34 6901 14215 5 960 1463 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join rPart4_s17 rPart4_s18))

end Collatz.RiseCapsR3.Cap14197.T023
