import Collatz.RiseCapsR3.Cap14197.T024Tab
import Collatz.RiseCapsR3.Cap14197.T023R02

namespace Collatz.RiseCapsR3.Cap14197.T024
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 259 to 277 step 8 as rPart2_s1

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 277 to 295 step 8 as rPart2_s2

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 295 to 313 step 8 as rPart2_s3

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 313 to 331 step 8 as rPart2_s4

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 331 to 349 step 8 as rPart2_s5

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 349 to 367 step 8 as rPart2_s6

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 367 to 385 step 8 as rPart2_s7

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 385 to 403 step 8 as rPart2_s8

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 403 to 421 step 8 as rPart2_s9

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 421 to 439 step 8 as rPart2_s10

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 439 to 457 step 8 as rPart2_s11

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 457 to 461 step 8 as rPart2_s12

theorem rPart2 : CertSideR3 pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 259 461 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)))

end Collatz.RiseCapsR3.Cap14197.T024
