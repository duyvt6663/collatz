import Collatz.RiseCapsR3.Cap14197.T025Tab
import Collatz.RiseCapsR3.Cap14197.T024R02

namespace Collatz.RiseCapsR3.Cap14197.T025
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 202 to 220 step 5 as rPart2_s1

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 220 to 238 step 5 as rPart2_s2

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 238 to 256 step 5 as rPart2_s3

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 256 to 274 step 5 as rPart2_s4

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 274 to 292 step 5 as rPart2_s5

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 292 to 310 step 5 as rPart2_s6

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 310 to 328 step 5 as rPart2_s7

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 328 to 346 step 5 as rPart2_s8

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 346 to 364 step 5 as rPart2_s9

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 364 to 382 step 5 as rPart2_s10

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 382 to 400 step 5 as rPart2_s11

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 400 to 404 step 5 as rPart2_s12

theorem rPart2 : CertSideR3 pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 202 404 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)))

end Collatz.RiseCapsR3.Cap14197.T025
