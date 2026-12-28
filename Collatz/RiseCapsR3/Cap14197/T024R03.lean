import Collatz.RiseCapsR3.Cap14197.T024Tab
import Collatz.RiseCapsR3.Cap14197.T023R03

namespace Collatz.RiseCapsR3.Cap14197.T024
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 461 to 479 step 8 as rPart3_s1

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 479 to 497 step 8 as rPart3_s2

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 497 to 515 step 8 as rPart3_s3

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 515 to 533 step 8 as rPart3_s4

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 533 to 551 step 8 as rPart3_s5

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 551 to 569 step 8 as rPart3_s6

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 569 to 587 step 8 as rPart3_s7

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 587 to 605 step 8 as rPart3_s8

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 605 to 623 step 8 as rPart3_s9

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 623 to 641 step 8 as rPart3_s10

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 641 to 659 step 8 as rPart3_s11

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 659 to 663 step 8 as rPart3_s12

theorem rPart3 : CertSideR3 pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 461 663 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)))

end Collatz.RiseCapsR3.Cap14197.T024
