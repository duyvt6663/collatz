import Collatz.RiseCapsR3.Cap14197.T015Tab
import Collatz.RiseCapsR3.Cap14197.Batch004

namespace Collatz.RiseCapsR3.Cap14197.T015
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 1194 to 1269 step 37 as rPart2_s1

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 1269 to 1344 step 37 as rPart2_s2

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 1344 to 1419 step 37 as rPart2_s3

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 1419 to 1494 step 37 as rPart2_s4

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 1494 to 1569 step 37 as rPart2_s5

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 1569 to 1644 step 37 as rPart2_s6

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 1644 to 1719 step 37 as rPart2_s7

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 1719 to 1794 step 37 as rPart2_s8

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 1794 to 1869 step 37 as rPart2_s9

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 1869 to 1944 step 37 as rPart2_s10

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 1944 to 2019 step 37 as rPart2_s11

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 2019 to 2094 step 37 as rPart2_s12

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 2094 to 2169 step 37 as rPart2_s13

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 2169 to 2244 step 37 as rPart2_s14

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 2244 to 2319 step 37 as rPart2_s15

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 2319 to 2353 step 37 as rPart2_s16

theorem rPart2 : CertSideR3 pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 1194 2353 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16))))

end Collatz.RiseCapsR3.Cap14197.T015
