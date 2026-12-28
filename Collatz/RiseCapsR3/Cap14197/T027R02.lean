import Collatz.RiseCapsR3.Cap14197.T027Tab
import Collatz.RiseCapsR3.Cap14197.T026R02

namespace Collatz.RiseCapsR3.Cap14197.T027
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 225 to 243 step 5 as rPart2_s1

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 243 to 261 step 5 as rPart2_s2

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 261 to 279 step 5 as rPart2_s3

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 279 to 297 step 5 as rPart2_s4

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 297 to 315 step 5 as rPart2_s5

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 315 to 333 step 5 as rPart2_s6

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 333 to 351 step 5 as rPart2_s7

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 351 to 369 step 5 as rPart2_s8

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 369 to 387 step 5 as rPart2_s9

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 387 to 405 step 5 as rPart2_s10

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 405 to 423 step 5 as rPart2_s11

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 423 to 441 step 5 as rPart2_s12

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 441 to 450 step 5 as rPart2_s13

theorem rPart2 : CertSideR3 pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 225 450 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) rPart2_s13))

end Collatz.RiseCapsR3.Cap14197.T027
