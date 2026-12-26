import Collatz.RiseCapsR3.Cap14197.T030Tab
import Collatz.RiseCapsR3.Cap14197.T029R02

namespace Collatz.RiseCapsR3.Cap14197.T030
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 258 to 276 step 8 as rPart2_s1

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 276 to 294 step 8 as rPart2_s2

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 294 to 312 step 8 as rPart2_s3

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 312 to 330 step 8 as rPart2_s4

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 330 to 348 step 8 as rPart2_s5

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 348 to 366 step 8 as rPart2_s6

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 366 to 384 step 8 as rPart2_s7

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 384 to 402 step 8 as rPart2_s8

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 402 to 420 step 8 as rPart2_s9

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 420 to 438 step 8 as rPart2_s10

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 438 to 456 step 8 as rPart2_s11

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 456 to 471 step 8 as rPart2_s12

theorem rPart2 : CertSideR3 pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 258 471 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)))

end Collatz.RiseCapsR3.Cap14197.T030
