import Collatz.RiseCapsR3.Cap14197.T025Tab
import Collatz.RiseCapsR3.Cap14197.T024R03

namespace Collatz.RiseCapsR3.Cap14197.T025
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 404 to 422 step 8 as rPart3_s1

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 422 to 440 step 8 as rPart3_s2

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 440 to 458 step 8 as rPart3_s3

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 458 to 476 step 8 as rPart3_s4

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 476 to 494 step 8 as rPart3_s5

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 494 to 512 step 8 as rPart3_s6

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 512 to 530 step 8 as rPart3_s7

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 530 to 548 step 8 as rPart3_s8

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 548 to 566 step 8 as rPart3_s9

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 566 to 584 step 8 as rPart3_s10

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 584 to 602 step 8 as rPart3_s11

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 from 602 to 606 step 8 as rPart3_s12

theorem rPart3 : CertSideR3 pt 14197 14227 384 384 1791 false 478 280 34 6933 13832 8 404 606 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)))

end Collatz.RiseCapsR3.Cap14197.T025
