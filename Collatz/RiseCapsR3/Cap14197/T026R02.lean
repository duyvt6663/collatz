import Collatz.RiseCapsR3.Cap14197.T026Tab
import Collatz.RiseCapsR3.Cap14197.T025R02

namespace Collatz.RiseCapsR3.Cap14197.T026
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 297 to 315 step 8 as rPart2_s1

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 315 to 333 step 8 as rPart2_s2

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 333 to 351 step 8 as rPart2_s3

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 351 to 369 step 8 as rPart2_s4

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 369 to 387 step 8 as rPart2_s5

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 387 to 405 step 8 as rPart2_s6

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 405 to 423 step 8 as rPart2_s7

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 423 to 441 step 8 as rPart2_s8

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 441 to 459 step 8 as rPart2_s9

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 459 to 477 step 8 as rPart2_s10

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 477 to 495 step 8 as rPart2_s11

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 495 to 513 step 8 as rPart2_s12

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 513 to 529 step 8 as rPart2_s13

theorem rPart2 : CertSideR3 pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 297 529 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) rPart2_s13))

end Collatz.RiseCapsR3.Cap14197.T026
