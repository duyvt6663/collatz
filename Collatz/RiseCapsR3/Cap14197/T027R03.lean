import Collatz.RiseCapsR3.Cap14197.T027Tab
import Collatz.RiseCapsR3.Cap14197.T026R03

namespace Collatz.RiseCapsR3.Cap14197.T027
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 450 to 468 step 5 as rPart3_s1

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 468 to 486 step 5 as rPart3_s2

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 486 to 504 step 5 as rPart3_s3

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 504 to 522 step 5 as rPart3_s4

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 522 to 540 step 5 as rPart3_s5

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 540 to 558 step 5 as rPart3_s6

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 558 to 576 step 5 as rPart3_s7

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 576 to 594 step 5 as rPart3_s8

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 594 to 612 step 5 as rPart3_s9

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 612 to 630 step 5 as rPart3_s10

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 630 to 648 step 5 as rPart3_s11

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 648 to 666 step 5 as rPart3_s12

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 666 to 675 step 5 as rPart3_s13

theorem rPart3 : CertSideR3 pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 450 675 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) rPart3_s13))

end Collatz.RiseCapsR3.Cap14197.T027
