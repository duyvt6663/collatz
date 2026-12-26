import Collatz.RiseCapsR3.Cap14197.T015Tab

namespace Collatz.RiseCapsR3.Cap14197.T015
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 2353 to 2428 step 37 as rPart3_s1

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 2428 to 2503 step 37 as rPart3_s2

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 2503 to 2578 step 37 as rPart3_s3

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 2578 to 2653 step 37 as rPart3_s4

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 2653 to 2728 step 37 as rPart3_s5

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 2728 to 2803 step 37 as rPart3_s6

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 2803 to 2878 step 37 as rPart3_s7

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 2878 to 2953 step 37 as rPart3_s8

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 2953 to 3028 step 37 as rPart3_s9

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 3028 to 3103 step 37 as rPart3_s10

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 3103 to 3178 step 37 as rPart3_s11

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 3178 to 3253 step 37 as rPart3_s12

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 3253 to 3328 step 37 as rPart3_s13

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 3328 to 3403 step 37 as rPart3_s14

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 3403 to 3478 step 37 as rPart3_s15

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 3478 to 3512 step 37 as rPart3_s16

theorem rPart3 : CertSideR3 pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 2353 3512 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16))))

end Collatz.RiseCapsR3.Cap14197.T015
