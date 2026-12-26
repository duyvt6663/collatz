import Collatz.RiseCapsR3.Cap14197.T028Tab

namespace Collatz.RiseCapsR3.Cap14197.T028
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 943 to 961 step 8 as rPart4_s1

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 961 to 979 step 8 as rPart4_s2

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 979 to 997 step 8 as rPart4_s3

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 997 to 1015 step 8 as rPart4_s4

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 1015 to 1033 step 8 as rPart4_s5

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 1033 to 1051 step 8 as rPart4_s6

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 1051 to 1069 step 8 as rPart4_s7

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 1069 to 1087 step 8 as rPart4_s8

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 1087 to 1105 step 8 as rPart4_s9

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 1105 to 1123 step 8 as rPart4_s10

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 1123 to 1141 step 8 as rPart4_s11

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 1141 to 1159 step 8 as rPart4_s12

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 1159 to 1177 step 8 as rPart4_s13

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 1177 to 1195 step 8 as rPart4_s14

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 1195 to 1213 step 8 as rPart4_s15

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 1213 to 1231 step 8 as rPart4_s16

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 1231 to 1241 step 8 as rPart4_s17

theorem rPart4 : CertSideR3 pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 943 1241 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) rPart4_s17)

end Collatz.RiseCapsR3.Cap14197.T028
