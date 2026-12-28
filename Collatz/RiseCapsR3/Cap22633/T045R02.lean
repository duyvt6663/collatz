import Collatz.RiseCapsR3.Cap22633.T045Tab
import Collatz.RiseCapsR3.Cap22633.T044R02

namespace Collatz.RiseCapsR3.Cap22633.T045
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 355 to 373 step 5 as rPart2_s1

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 373 to 391 step 5 as rPart2_s2

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 391 to 409 step 5 as rPart2_s3

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 409 to 427 step 5 as rPart2_s4

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 427 to 445 step 5 as rPart2_s5

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 445 to 463 step 5 as rPart2_s6

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 463 to 481 step 5 as rPart2_s7

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 481 to 499 step 5 as rPart2_s8

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 499 to 517 step 5 as rPart2_s9

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 517 to 535 step 5 as rPart2_s10

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 535 to 553 step 5 as rPart2_s11

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 553 to 571 step 5 as rPart2_s12

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 571 to 589 step 5 as rPart2_s13

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 589 to 607 step 5 as rPart2_s14

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 607 to 625 step 5 as rPart2_s15

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 625 to 643 step 5 as rPart2_s16

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 643 to 661 step 5 as rPart2_s17

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 661 to 679 step 5 as rPart2_s18

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 679 to 697 step 5 as rPart2_s19

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 697 to 710 step 5 as rPart2_s20

theorem rPart2 : CertSideR3 pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 355 710 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) (CertSideR3.join rPart2_s19 rPart2_s20)))

end Collatz.RiseCapsR3.Cap22633.T045
