import Collatz.RiseCapsR3.Cap14197.T030Tab
import Collatz.RiseCapsR3.Cap14197.T029R03

namespace Collatz.RiseCapsR3.Cap14197.T030
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 471 to 489 step 8 as rPart3_s1

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 489 to 507 step 8 as rPart3_s2

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 507 to 525 step 8 as rPart3_s3

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 525 to 543 step 8 as rPart3_s4

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 543 to 561 step 8 as rPart3_s5

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 561 to 579 step 8 as rPart3_s6

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 579 to 597 step 8 as rPart3_s7

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 597 to 615 step 8 as rPart3_s8

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 615 to 633 step 8 as rPart3_s9

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 633 to 651 step 8 as rPart3_s10

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 651 to 669 step 8 as rPart3_s11

r3SideRPart pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 from 669 to 684 step 8 as rPart3_s12

theorem rPart3 : CertSideR3 pt 14197 14227 5248 384 1791 false 3548 2076 34 21 8968 10 471 684 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)))

end Collatz.RiseCapsR3.Cap14197.T030
